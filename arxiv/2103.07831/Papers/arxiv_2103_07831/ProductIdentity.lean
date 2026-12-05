module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Log
public import Papers.arxiv_2103_07831.LogSurface
public import Papers.arxiv_2103_07831.Partitions
public import Papers.arxiv_2103_07831.NuIdentity

import Mathlib.RingTheory.PowerSeries.Binomial
import Papers.arxiv_2103_07831.DerivationIdentity

/-!
# Product Identity for Taylor Coefficient Building Blocks $F(x, r, a)$

This module formalizes Theorem `\ref{t F prod}` (`\eqref{F prod}`) from Section 3 of Mario
DeFranco, *On Taylor series of zeros with general base function* (`arXiv:2103.07831v1`,
`main.tex`, lines 530–646):
$$
\sum_{s \in S(M, a)} \prod_{i=1}^a F\Bigl(\sum_{m \in s_i} x_m, |s_i| - 1, 1\Bigr) =
  F\Bigl(\sum_{i=1}^M x_i, M - 1, a\Bigr)
$$
for integers $1 \le a \le M$.

## Main declarations

- `Papers.arxiv_2103_07831.tailSubseqFinset`: finite set of sub-compositions `μ ≤ ν`
  supported on `Finset.Icc 2 (R + 1)`.
- `Papers.arxiv_2103_07831.subset_tail_binomial_identity`: the core subset and tail-composition
  binomial identity (`main.tex` lines 573–583) proved via
  `sum_powerset_iterate_powerSeries_derivative_prod` (`DerivationIdentity.lean`).
- `Papers.arxiv_2103_07831.stirling_log_powerSeries_deriv_identity`: the explicit formal
  logarithmic power-series derivative identity (`main.tex` lines 628–634).
- `Papers.arxiv_2103_07831.sum_orderedSetPartition_prod_taylorZeroCoeffF`: general finite-set
  `OrderedSetPartition H a` form of the product identity.
- `Papers.arxiv_2103_07831.sum_setPartitionsNat_prod_taylorZeroCoeffF`: interval `[1, M]` form
  over `setPartitionsNat M a`.
- `Papers.arxiv_2103_07831.sum_setPartitionsFin_prod_taylorZeroCoeffF`: `Finset.range M` form
  over `setPartitionsFin M a`.
- `Papers.arxiv_2103_07831.sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset`: list/multiset
  specialization for `I : List (Fin d)` and `multisetPartOfSetPart I s i`.

## Source correspondence

- `main.tex` (`arXiv:2103.07831v1`, Section 3, lines 530–646):
  - Equations `\eqref{uc factor}`–`\eqref{right factor}` (lines 573–583):
    `subset_tail_binomial_identity`.
  - Lines 628–634: `stirling_log_powerSeries_deriv_identity`.
  - Theorem `\ref{t F prod}` (`\eqref{F prod}`, lines 530–535):
    `sum_orderedSetPartition_prod_taylorZeroCoeffF`,
    `sum_setPartitionsNat_prod_taylorZeroCoeffF`,
    `sum_setPartitionsFin_prod_taylorZeroCoeffF`, and
    `sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

open scoped Finset
open Combinatorics (zChoose zChoose_natCast_right zChoose_of_neg)

/-! ### 1. PowerSeries helpers and tail-composition splitting -/

section PowerSeriesHelpers

private lemma prod_binomialSeries_finset {ι : Type*} (s : Finset ι) (x : ι → ℂ) :
    ∏ i ∈ s, PowerSeries.binomialSeries ℂ (x i) =
      PowerSeries.binomialSeries ℂ (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, PowerSeries.binomialSeries_add]

private lemma prod_pow_finset {R ι : Type*} [CommMonoid R] (base : R) (s : Finset ι)
    (e : ι → ℕ) : ∏ i ∈ s, base ^ (e i) = base ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, pow_add]

private lemma derivative_X_pow_succ_R {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.derivative (R := R) ((PowerSeries.X : PowerSeries R) ^ (n + 1)) =
      PowerSeries.C ((n + 1 : ℕ) : R) * (PowerSeries.X : PowerSeries R) ^ n := by
  rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel,
    PowerSeries.C_eq_algebraMap]
  simp

private lemma iterate_derivative_C_mul_ps (c : ℂ) (g : PowerSeries ℂ) :
    ∀ n : ℕ, ((PowerSeries.derivative (R := ℂ))^[n]) (PowerSeries.C c * g) =
      PowerSeries.C c * ((PowerSeries.derivative (R := ℂ))^[n]) g
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_C_mul_ps c g n, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, Function.iterate_succ_apply']

private lemma constantCoeff_iterate_derivative_X_pow_mul_binomial (K k : ℕ) (c : ℂ) :
    PowerSeries.constantCoeff
        (((PowerSeries.derivative (R := ℂ))^[K])
          ((PowerSeries.X : PowerSeries ℂ) ^ k * PowerSeries.binomialSeries ℂ c)) =
      (K.factorial : ℂ) * zChoose c ((K : ℤ) - k) := by
  rw [PowerSeries.constantCoeff_iterate_derivative]
  congr 1
  by_cases hle : k ≤ K
  · rw [show (K : ℤ) - k = ((K - k : ℕ) : ℤ) by omega, zChoose_natCast_right]
    nth_rw 1 [show K = (K - k) + k from (Nat.sub_add_cancel hle).symm]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  · rw [zChoose_of_neg _ (by omega), PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro p hp
    have hp1 : p.1 ≤ K := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_right p.1 p.2
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]

private lemma compTailSum_le_weight (μ : ℕ →₀ ℕ) : compTailSum μ ≤ compTailWeight μ := by
  rw [compTailSum_def, compTailWeight_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact Nat.le_mul_of_pos_left (μ i) (by omega)
  · exact le_rfl

private lemma compTailSum_add (μ₁ μ₂ : ℕ →₀ ℕ) :
    compTailSum (μ₁ + μ₂) = compTailSum μ₁ + compTailSum μ₂ := by
  rw [compTailSum_def, compTailSum_def, compTailSum_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by split_ifs <;> simp)

private lemma compTailWeight_add (μ₁ μ₂ : ℕ →₀ ℕ) :
    compTailWeight (μ₁ + μ₂) = compTailWeight μ₁ + compTailWeight μ₂ := by
  rw [compTailWeight_def, compTailWeight_def, compTailWeight_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by split_ifs <;> simp [mul_add])

private lemma compTail_erase_one_aux (μ : ℕ →₀ ℕ) (f : ℕ → ℕ → ℕ) (hf1 : f 1 (μ 1) = 0) :
    ((μ.erase 1).sum f) = μ.sum f := by
  classical
  rw [Finsupp.sum, Finsupp.sum, Finsupp.support_erase]
  refine Finset.sum_subset_zero_on_sdiff (Finset.erase_subset 1 μ.support) (fun i hi ↦ by
    have h1 : i = 1 := by_contra fun h ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_erase.mpr ⟨h, (Finset.mem_sdiff.mp hi).1⟩)
    subst h1; exact hf1) (fun i hi ↦ by simp [Finsupp.erase_ne (Finset.mem_erase.mp hi).1])

private lemma compTailSum_erase_one (μ : ℕ →₀ ℕ) : compTailSum (μ.erase 1) = compTailSum μ := by
  rw [compTailSum_def, compTailSum_def]; exact compTail_erase_one_aux μ _ (by simp)

private lemma compTailWeight_erase_one (μ : ℕ →₀ ℕ) :
    compTailWeight (μ.erase 1) = compTailWeight μ := by
  rw [compTailWeight_def, compTailWeight_def]; exact compTail_erase_one_aux μ _ (by simp)

private lemma tailSubseq_support_sub {μ ν : ℕ →₀ ℕ} {R : ℕ}
    (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1)) (hμ : μ ≤ ν) :
    μ.support ⊆ Finset.Icc 2 (R + 1) := fun i hi ↦
  hsupp (Finsupp.mem_support_iff.mpr fun h0 ↦
    Finsupp.mem_support_iff.mp hi (Nat.eq_zero_of_le_zero (h0 ▸ hμ i)))

private lemma tailSubseq_sum_eq_Icc {μ ν : ℕ →₀ ℕ} {R : ℕ}
    (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1)) (hμ : μ ≤ ν) :
    compTailSum μ = ∑ i ∈ Finset.Icc 2 (R + 1), μ i := by
  rw [compTailSum_def, Finsupp.sum, Finset.sum_subset (tailSubseq_support_sub hsupp hμ)
    (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).1]

private lemma tailSubseq_weight_eq_Icc {μ ν : ℕ →₀ ℕ} {R : ℕ}
    (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1)) (hμ : μ ≤ ν) :
    compTailWeight μ = ∑ i ∈ Finset.Icc 2 (R + 1), (i - 1) * μ i := by
  rw [compTailWeight_def, Finsupp.sum, Finset.sum_subset (tailSubseq_support_sub hsupp hμ)
    (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).1]

private noncomputable def tailCountMap (R : ℕ) (ν : ℕ →₀ ℕ)
    (T : Finset (Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1))) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 2 (R + 1))
    (fun i ↦ if h : i ∈ Finset.Icc 2 (R + 1) then #{r : Fin (ν i) | ⟨⟨i, h⟩, r⟩ ∈ T} else 0)
    (fun _ hi ↦ by by_contra hnot; simp [hnot] at hi)

private lemma tailCountMap_le (R : ℕ) (ν : ℕ →₀ ℕ)
    (T : Finset (Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1))) :
    tailCountMap R ν T ≤ ν := fun i ↦ by
  simp only [tailCountMap, Finsupp.onFinset_apply]
  split_ifs with hi
  · exact (Finset.card_le_univ _).trans_eq (Finset.card_fin _)
  · exact Nat.zero_le _

private lemma tailFiber_card {R : ℕ} {ν : ℕ →₀ ℕ}
    (T : Finset (Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1))) (i : Finset.Icc 2 (R + 1)) :
    #{t ∈ T | t.1 = i} = tailCountMap R ν T i.1 := by
  have hfib : {t ∈ T | t.1 = i} =
      (Finset.univ.filter (fun r : Fin (ν i.1) ↦ ⟨i, r⟩ ∈ T)).map
        ⟨fun r ↦ ⟨i, r⟩, fun _ _ h ↦ by cases h; rfl⟩ := by
    ext ⟨j, r⟩
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ht, hji⟩ ↦ by subst hji; exact ⟨r, ht, rfl⟩,
      fun ⟨r', hr', hjr⟩ ↦ by cases hjr; exact ⟨hr', rfl⟩⟩
  rw [hfib, Finset.card_map]
  simp only [tailCountMap, Finsupp.onFinset_apply, i.2, ↓reduceDIte]

private lemma card_tailSet {R : ℕ} {ν : ℕ →₀ ℕ} (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1))
    (T : Finset (Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1))) :
    T.card = compTailSum (tailCountMap R ν T) := by
  rw [tailSubseq_sum_eq_Icc hsupp (tailCountMap_le R ν T),
    Finset.card_eq_sum_card_fiberwise (f := fun t ↦ t.1) (fun t _ ↦ Finset.mem_univ t.1),
    ← Finset.sum_coe_sort (Finset.Icc 2 (R + 1)) (tailCountMap R ν T)]
  exact Finset.sum_congr rfl fun i _ ↦ tailFiber_card T i

private lemma sum_tailSet_fst {R : ℕ} {ν : ℕ →₀ ℕ} (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1))
    (T : Finset (Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1))) :
    ∑ t ∈ T, t.1.1 = compTailSum (tailCountMap R ν T) + compTailWeight (tailCountMap R ν T) := by
  let μ := tailCountMap R ν T
  rw [tailSubseq_sum_eq_Icc hsupp (tailCountMap_le R ν T),
    tailSubseq_weight_eq_Icc hsupp (tailCountMap_le R ν T), ← Finset.sum_add_distrib,
    ← Finset.sum_coe_sort (Finset.Icc 2 (R + 1)) (fun i ↦ μ i + (i - 1) * μ i),
    ← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.univ)
      (g := fun t ↦ t.1) (fun t _ ↦ Finset.mem_univ t.1) (fun t ↦ t.1.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ t ∈ T with t.1 = i, t.1.1 = (#{t ∈ T | t.1 = i}) * i.1 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
  rw [hconst, tailFiber_card T i]
  have hi2 : 2 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  calc μ i.1 * i.1 = μ i.1 * (1 + (i.1 - 1)) := by rw [Nat.add_sub_cancel' (by omega)]
    _ = μ i.1 + (i.1 - 1) * μ i.1 := by ring

/-- Finite set of sub-compositions `μ ≤ ν` supported on `Finset.Icc 2 (R + 1)`. -/
noncomputable def tailSubseqFinset (R : ℕ) (ν : ℕ →₀ ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.Icc 2 (R + 1)).pi (fun i ↦ Finset.Iic (ν i))).image
    (fun f ↦ Finsupp.onFinset (Finset.Icc 2 (R + 1))
      (fun i ↦ if h : i ∈ Finset.Icc 2 (R + 1) then f i h else 0)
      (fun _ hi ↦ by by_contra hnot; simp [hnot] at hi))

/-- Definitional formula for `tailSubseqFinset`. -/
theorem tailSubseqFinset_def (R : ℕ) (ν : ℕ →₀ ℕ) :
    tailSubseqFinset R ν =
      ((Finset.Icc 2 (R + 1)).pi (fun i ↦ Finset.Iic (ν i))).image
        (fun f ↦ Finsupp.onFinset (Finset.Icc 2 (R + 1))
          (fun i ↦ if h : i ∈ Finset.Icc 2 (R + 1) then f i h else 0)
          (fun _ hi ↦ by by_contra hnot; simp [hnot] at hi)) := rfl

/-- Membership in `tailSubseqFinset R ν` characterizes `μ ≤ ν` when `ν.support ⊆ Icc 2 (R + 1)`. -/
theorem mem_tailSubseqFinset_iff {R : ℕ} {ν μ : ℕ →₀ ℕ}
    (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1)) :
    μ ∈ tailSubseqFinset R ν ↔ μ ≤ ν := by
  classical
  simp only [tailSubseqFinset_def, Finset.mem_image, Finset.mem_pi, Finset.mem_Iic]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    rw [Finsupp.onFinset_apply]; split_ifs with hi
    · exact hf i hi
    · exact Nat.zero_le _
  · intro hμ
    refine ⟨fun i _ ↦ μ i, fun i _ ↦ hμ i, ?_⟩
    ext i; rw [Finsupp.onFinset_apply]; split_ifs with hi
    · rfl
    · have h0 : ν i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hsupp hs)
      exact (Nat.eq_zero_of_le_zero (h0 ▸ hμ i)).symm

private lemma sum_powerset_sigma_fin {ν : ℕ →₀ ℕ} {R : ℕ}
    (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1)) {M : Type*} [AddCommMonoid M]
    (g : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → M) :
    ∑ T ∈ (Finset.univ : Finset (Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1))).powerset,
        g (tailCountMap R ν T) (ν - tailCountMap R ν T) =
      ∑ μ ∈ tailSubseqFinset R ν,
        (∏ i ∈ Finset.Icc 2 (R + 1), (ν i).choose (μ i)) • g μ (ν - μ) := by
  classical
  let ιT := Σ i : Finset.Icc 2 (R + 1), Fin (ν i.1)
  have hmaps : ∀ T ∈ (Finset.univ : Finset ιT).powerset,
      tailCountMap R ν T ∈ tailSubseqFinset R ν := fun T _ ↦
    (mem_tailSubseqFinset_iff hsupp).mpr (tailCountMap_le R ν T)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun T ↦ g (tailCountMap R ν T) (ν - tailCountMap R ν T))]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ_le : μ ≤ ν := (mem_tailSubseqFinset_iff hsupp).mp hμ
  rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]), Finset.sum_const]
  congr 1
  let fiberEquiv :
      { T : Finset ιT // T ∈ (Finset.univ : Finset ιT).powerset ∧ tailCountMap R ν T = μ } ≃
        ((i : Finset.Icc 2 (R + 1)) →
          Finset.powersetCard (μ i.1) (Finset.univ : Finset (Fin (ν i.1)))) :=
    { toFun := fun T i ↦
        ⟨Finset.univ.filter (fun r : Fin (ν i.1) ↦ ⟨i, r⟩ ∈ T.1), by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hcnt := congrArg (fun f : ℕ →₀ ℕ ↦ f i.1) T.2.2
          simpa only [tailCountMap, Finsupp.onFinset_apply, i.2, ↓reduceDIte] using hcnt⟩
      invFun := fun f ↦
        ⟨(Finset.Icc 2 (R + 1)).attach.sigma (fun i ↦ (f i).1), by
          refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          ext j; simp only [tailCountMap, Finsupp.onFinset_apply]
          by_cases hj : j ∈ Finset.Icc 2 (R + 1)
          · simp only [hj, ↓reduceDIte]
            have hset : Finset.univ.filter (fun r : Fin (ν j) ↦
                ⟨⟨j, hj⟩, r⟩ ∈ (Finset.Icc 2 (R + 1)).attach.sigma (fun i ↦ (f i).1)) =
                (f ⟨j, hj⟩).1 := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sigma,
                Finset.mem_attach, true_and]
            rw [hset]; exact (Finset.mem_powersetCard.mp (f ⟨j, hj⟩).2).2
          · simp only [hj, ↓reduceDIte]
            have h0j : ν j = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hj (hsupp hs)
            exact (Nat.eq_zero_of_le_zero (h0j ▸ hμ_le j)).symm⟩
      left_inv := fun T ↦ Subtype.ext (Finset.ext fun ⟨i, r⟩ ↦ by rw [Finset.mem_sigma]; simp)
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext (Finset.ext fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Finset.mem_sigma]; simp) }
  have hcard_filt : #{T ∈ (Finset.univ : Finset ιT).powerset | tailCountMap R ν T = μ} =
      Fintype.card
        { T : Finset ιT // T ∈ (Finset.univ : Finset ιT).powerset ∧ tailCountMap R ν T = μ } := by
    rw [Fintype.card_subtype]; congr 1; ext T; simp
  rw [hcard_filt, Fintype.card_congr fiberEquiv, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort (Finset.Icc 2 (R + 1)) (fun i ↦ (ν i).choose (μ i))

private lemma powerset_sum_split {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Type*} [AddCommMonoid M]
    (g : Finset α → Finset β → M) :
    ∑ w ∈ (Finset.univ : Finset (α ⊕ β)).powerset,
        g (Finset.univ.filter fun a ↦ Sum.inl a ∈ w)
          (Finset.univ.filter fun b ↦ Sum.inr b ∈ w) =
      ∑ u ∈ (Finset.univ : Finset α).powerset,
        ∑ T ∈ (Finset.univ : Finset β).powerset, g u T := by
  let e : Finset (α ⊕ β) ≃ Finset α × Finset β :=
    { toFun := fun w ↦
        (Finset.univ.filter (fun a ↦ Sum.inl a ∈ w),
         Finset.univ.filter (fun b ↦ Sum.inr b ∈ w))
      invFun := fun p ↦ p.1.disjSum p.2
      left_inv := fun w ↦ by ext (a | b) <;> simp
      right_inv := fun ⟨u, T⟩ ↦ by ext x <;> simp }
  rw [Finset.powerset_univ, Finset.powerset_univ, Finset.powerset_univ]
  change ∑ w : Finset (α ⊕ β), g (e w).1 (e w).2 = _
  rw [Fintype.sum_equiv e _ (fun p : Finset α × Finset β ↦ g p.1 p.2) fun _ ↦ rfl,
    ← Finset.univ_product_univ, Finset.sum_product]

private def powersetRangeEquivFinsetFin (M : ℕ) :
    (Finset.univ : Finset (Fin M)).powerset ≃ (Finset.range M).powerset where
  toFun u := ⟨u.1.map ⟨Fin.val, Fin.val_injective⟩, Finset.mem_powerset.mpr fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_range.mpr i.2⟩
  invFun u := ⟨(Finset.univ : Finset (Fin M)).filter (fun i ↦ i.1 ∈ u.1),
    Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  left_inv u := by apply Subtype.ext; ext i; simp
  right_inv u := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦
      ⟨⟨x, Finset.mem_range.mp (Finset.mem_powerset.mp u.2 hx)⟩, hx, rfl⟩⟩

end PowerSeriesHelpers

/-! ### 2. Unified power-series splitting, Stirling-log identity, and tail binomial identity -/

section GeneratingSeries

private lemma prod_Icc_X_pow_eq {R : Type*} [CommRing R] {L : ℕ} {μ ν : ℕ →₀ ℕ}
    (hν : ν.support ⊆ Finset.Icc 2 (L + 1)) (hμ : μ ≤ ν) :
    (∏ i ∈ Finset.Icc 2 (L + 1), ((PowerSeries.X : PowerSeries R) ^ i) ^ (μ i)) =
      (PowerSeries.X : PowerSeries R) ^ (compTailSum μ + compTailWeight μ) := by
  have hmul : ∀ i ∈ Finset.Icc 2 (L + 1),
      ((PowerSeries.X : PowerSeries R) ^ i) ^ (μ i) =
        (PowerSeries.X : PowerSeries R) ^ (μ i + (i - 1) * μ i) := fun i hi ↦ by
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [← pow_mul]; congr 1
    calc i * μ i = (1 + (i - 1)) * μ i := by rw [Nat.add_sub_cancel' (by omega)]
      _ = μ i + (i - 1) * μ i := by ring
  rw [Finset.prod_congr rfl hmul, prod_pow_finset, Finset.sum_add_distrib,
    ← tailSubseq_sum_eq_Icc hν hμ, ← tailSubseq_weight_eq_Icc hν hμ]

private lemma sum_powerset_tail_powerSeries {R : Type*} [CommRing R] {L a b : ℕ} (ha : 1 ≤ a)
    (g : Fin L → PowerSeries R) {ν : ℕ →₀ ℕ} (hν : ν.support ⊆ Finset.Icc 2 (L + 1)) :
    ∑ v ∈ (Finset.univ : Finset (Fin L)).powerset,
      ∑ μ ∈ tailSubseqFinset L ν,
        (∏ i ∈ Finset.Icc 2 (L + 1), ((ν i).choose (μ i) : R)) •
          ((if v = Finset.univ ∧ ν - μ = 0 then (PowerSeries.X : PowerSeries R) ^ a
            else ((PowerSeries.derivative (R := R))^[(Finset.univ \ v).card +
                compTailSum (ν - μ) - 1])
              (PowerSeries.C (a : R) * (PowerSeries.X : PowerSeries R) ^ (a - 1) *
                ((∏ i ∈ Finset.univ \ v, g i) *
                  (PowerSeries.X : PowerSeries R) ^
                    (compTailSum (ν - μ) + compTailWeight (ν - μ))))) *
            ((PowerSeries.derivative (R := R))^[v.card + compTailSum μ])
              ((PowerSeries.X : PowerSeries R) ^ b *
                ((∏ i ∈ v, g i) *
                  (PowerSeries.X : PowerSeries R) ^ (compTailSum μ + compTailWeight μ)))) =
      ((PowerSeries.derivative (R := R))^[L + compTailSum ν])
        ((PowerSeries.X : PowerSeries R) ^ a * (PowerSeries.X : PowerSeries R) ^ b *
          ((∏ i : Fin L, g i) *
            (PowerSeries.X : PowerSeries R) ^ (compTailSum ν + compTailWeight ν))) := by
  classical
  let ιT := Σ i : Finset.Icc 2 (L + 1), Fin (ν i.1)
  let s : Finset (Fin L ⊕ ιT) := Finset.univ
  let δ := PowerSeries.derivative (R := R)
  let fA : PowerSeries R := PowerSeries.X ^ a
  let fB : PowerSeries R := PowerSeries.X ^ b
  let f : Fin L ⊕ ιT → PowerSeries R := fun z ↦ match z with
    | Sum.inl i => g i
    | Sum.inr ⟨i, _⟩ => (PowerSeries.X : PowerSeries R) ^ i.1
  have hid := sum_powerset_iterate_powerSeries_derivative_prod s fA fB f
  have hS_univ : compTailSum ν = Fintype.card ιT := by
    rw [Fintype.card_sigma, tailSubseq_sum_eq_Icc hν le_rfl,
      ← Finset.sum_coe_sort (Finset.Icc 2 (L + 1)) ν]; simp
  have hW_univ : compTailSum ν + compTailWeight ν = ∑ t : ιT, t.1.1 := by
    have hcm : tailCountMap L ν (Finset.univ : Finset ιT) = ν := by
      ext i; simp only [tailCountMap, Finsupp.onFinset_apply]
      split_ifs with hi
      · simp
      · exact (Finsupp.notMem_support_iff.mp fun hs ↦ hi (hν hs)).symm
    simpa [hcm] using (sum_tailSet_fst hν (Finset.univ : Finset ιT)).symm
  have hcard_s : s.card = L + compTailSum ν := by
    change Fintype.card (Fin L ⊕ ιT) = _; rw [Fintype.card_sum, Fintype.card_fin, ← hS_univ]
  have hprod_s : ∏ z ∈ s, f z = (∏ i : Fin L, g i) *
      (PowerSeries.X : PowerSeries R) ^ (compTailSum ν + compTailWeight ν) := by
    change ∏ z : Fin L ⊕ ιT, f z = _
    rw [Fintype.prod_sum_type]; simp only [f]; rw [prod_pow_finset, ← hW_univ]
  rw [hcard_s, hprod_s] at hid; rw [← hid]
  have hterm : ∀ w ∈ s.powerset,
      let v : Finset (Fin L) := Finset.univ.filter fun m ↦ Sum.inl m ∈ w
      let T : Finset ιT := Finset.univ.filter fun t ↦ Sum.inr t ∈ w
      let μ : ℕ →₀ ℕ := tailCountMap L ν T
      derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i) =
        (if v = Finset.univ ∧ ν - μ = 0 then (PowerSeries.X : PowerSeries R) ^ a
          else (δ^[(Finset.univ \ v).card + compTailSum (ν - μ) - 1])
            (PowerSeries.C (a : R) * (PowerSeries.X : PowerSeries R) ^ (a - 1) *
              ((∏ i ∈ Finset.univ \ v, g i) *
                (PowerSeries.X : PowerSeries R) ^
                  (compTailSum (ν - μ) + compTailWeight (ν - μ))))) *
          (δ^[v.card + compTailSum μ])
            ((PowerSeries.X : PowerSeries R) ^ b * ((∏ i ∈ v, g i) *
              (PowerSeries.X : PowerSeries R) ^ (compTailSum μ + compTailWeight μ))) := by
    intro w _; dsimp only
    let v : Finset (Fin L) := Finset.univ.filter fun m ↦ Sum.inl m ∈ w
    let T : Finset ιT := Finset.univ.filter fun t ↦ Sum.inr t ∈ w
    let μ : ℕ →₀ ℕ := tailCountMap L ν T
    have hμ_le : μ ≤ ν := tailCountMap_le L ν T
    have hw_eq : w = v.disjSum T := by ext (m | t) <;> simp [v, T]
    have hsdiff_eq : s \ w = (Finset.univ \ v).disjSum (Finset.univ \ T) := by
      ext (m | t) <;> simp [s, v, T]
    have hT_card : T.card = compTailSum μ := card_tailSet hν T
    have hcomp_T_card : (Finset.univ \ T).card = compTailSum (ν - μ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, ← hS_univ, hT_card]
      have hadd := compTailSum_add μ (ν - μ); rw [add_tsub_cancel_of_le hμ_le] at hadd; omega
    have hcomp_T_wt : ∑ t ∈ Finset.univ \ T, t.1.1 =
        compTailSum (ν - μ) + compTailWeight (ν - μ) := by
      have htot := Finset.sum_sdiff (Finset.subset_univ T) (f := fun t : ιT ↦ t.1.1)
      have haddS := compTailSum_add μ (ν - μ); have haddW := compTailWeight_add μ (ν - μ)
      rw [add_tsub_cancel_of_le hμ_le] at haddS haddW
      have hT_wt := sum_tailSet_fst hν T
      rw [hT_wt] at htot; linarith [htot, hW_univ, haddS, haddW]
    have hw_card : w.card = v.card + compTailSum μ := by rw [hw_eq, Finset.card_disjSum, hT_card]
    have hsdiff_card : (s \ w).card = (Finset.univ \ v).card + compTailSum (ν - μ) := by
      rw [hsdiff_eq, Finset.card_disjSum, hcomp_T_card]
    have hw_prod : ∏ i ∈ w, f i = (∏ i ∈ v, g i) *
        (PowerSeries.X : PowerSeries R) ^ (compTailSum μ + compTailWeight μ) := by
      rw [hw_eq, Finset.prod_disjSum]; simp only [f]
      rw [prod_pow_finset, sum_tailSet_fst hν T]
    have hsdiff_prod : ∏ i ∈ s \ w, f i = (∏ i ∈ Finset.univ \ v, g i) *
        (PowerSeries.X : PowerSeries R) ^ (compTailSum (ν - μ) + compTailWeight (ν - μ)) := by
      rw [hsdiff_eq, Finset.prod_disjSum]; simp only [f]
      rw [prod_pow_finset, hcomp_T_wt]
    have hzero_iff : (s \ w).card = 0 ↔ v = Finset.univ ∧ ν - μ = 0 := by
      rw [hsdiff_card, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff]
      refine ⟨fun ⟨hv, hS⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hsub0⟩ ↦ by simp [hv, hsub0, compTailSum_def]⟩
      ext i; by_cases hi : i ∈ Finset.Icc 2 (L + 1)
      · have hle : (ν - μ) i ≤ compTailSum (ν - μ) := by
          rw [tailSubseq_sum_eq_Icc hν tsub_le_self]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · have hν0 : ν i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hν hs)
        simp [Finsupp.tsub_apply, hν0]
    rw [hw_card, hw_prod]; congr 1
    by_cases h0 : (s \ w).card = 0
    · rw [derivSetLeft_def, ite_eq_left_iff.mpr (fun hne ↦ absurd h0 hne),
        ite_eq_left_iff.mpr (fun hne ↦ absurd (hzero_iff.mp h0) hne)]
    · rw [derivSetLeft_def, ite_eq_right h0, ite_eq_right (fun hc ↦ h0 (hzero_iff.mpr hc)),
        hsdiff_card, hsdiff_prod]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
      rw [show fA = (PowerSeries.X : PowerSeries R) ^ (k + 1) from rfl,
        show δ = PowerSeries.derivative from rfl, derivative_X_pow_succ_R]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rfl
  let pairSplit : Finset (Fin L) → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → PowerSeries R := fun v μ μ' ↦
    (if v = Finset.univ ∧ μ' = 0 then (PowerSeries.X : PowerSeries R) ^ a
      else (δ^[(Finset.univ \ v).card + compTailSum μ' - 1])
        (PowerSeries.C (a : R) * (PowerSeries.X : PowerSeries R) ^ (a - 1) *
          ((∏ i ∈ Finset.univ \ v, g i) * (PowerSeries.X : PowerSeries R) ^
            (compTailSum μ' + compTailWeight μ')))) *
      (δ^[v.card + compTailSum μ]) ((PowerSeries.X : PowerSeries R) ^ b *
        ((∏ i ∈ v, g i) * (PowerSeries.X : PowerSeries R) ^ (compTailSum μ + compTailWeight μ)))
  have hsum_w :
      ∑ w ∈ s.powerset, derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i) =
        ∑ v ∈ (Finset.univ : Finset (Fin L)).powerset, ∑ μ ∈ tailSubseqFinset L ν,
          (∏ i ∈ Finset.Icc 2 (L + 1), ((ν i).choose (μ i) : R)) • pairSplit v μ (ν - μ) := by
    rw [Finset.sum_congr rfl hterm]
    change ∑ w ∈ (Finset.univ : Finset (Fin L ⊕ ιT)).powerset,
        pairSplit (Finset.univ.filter fun m ↦ Sum.inl m ∈ w)
          (tailCountMap L ν (Finset.univ.filter fun t ↦ Sum.inr t ∈ w))
          (ν - tailCountMap L ν (Finset.univ.filter fun t ↦ Sum.inr t ∈ w)) = _
    rw [powerset_sum_split (fun v T ↦ pairSplit v (tailCountMap L ν T) (ν - tailCountMap L ν T)),
      Finset.powerset_univ]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simpa only [← Nat.cast_prod, Nat.cast_smul_eq_nsmul] using
        sum_powerset_sigma_fin hν (pairSplit v)
  exact hsum_w.symm

/-- Explicit formal logarithmic/Stirling generating-series derivative identity relating the
powerset sum over `Fin l` and `tailSubseqFinset l ν` to the iterated derivative of
`X ^ a * X ^ b * log R ^ (∑ i, n i) * ∏ i, X ^ (i * ν i)`. -/
theorem stirling_log_powerSeries_deriv_identity {R : Type*} [CommRing R] [Algebra ℚ R]
    {l a b : ℕ} (ha : 1 ≤ a) (n : Fin l → ℕ) {ν : ℕ →₀ ℕ}
    (hν_supp : ν.support ⊆ Finset.Icc 2 (l + 1)) :
    ∑ v ∈ (Finset.univ : Finset (Fin l)).powerset,
      ∑ μ ∈ tailSubseqFinset l ν,
        (∏ i ∈ Finset.Icc 2 (l + 1), ((ν i).choose (μ i) : R)) •
          ((if v = Finset.univ ∧ ν - μ = 0 then (PowerSeries.X : PowerSeries R) ^ a
            else ((PowerSeries.derivative (R := R))^[(Finset.univ \ v).card +
                compTailSum (ν - μ) - 1])
              (PowerSeries.C (a : R) * (PowerSeries.X : PowerSeries R) ^ (a - 1) *
                ((PowerSeries.log R) ^ (∑ i ∈ Finset.univ \ v, n i) *
                  ∏ i ∈ Finset.Icc 2 (l + 1),
                    ((PowerSeries.X : PowerSeries R) ^ i) ^ (ν i - μ i)))) *
            ((PowerSeries.derivative (R := R))^[v.card + compTailSum μ])
              ((PowerSeries.X : PowerSeries R) ^ b *
                ((PowerSeries.log R) ^ (∑ i ∈ v, n i) *
                  ∏ i ∈ Finset.Icc 2 (l + 1), ((PowerSeries.X : PowerSeries R) ^ i) ^ (μ i)))) =
      ((PowerSeries.derivative (R := R))^[l + compTailSum ν])
        ((PowerSeries.X : PowerSeries R) ^ a * (PowerSeries.X : PowerSeries R) ^ b *
          ((PowerSeries.log R) ^ (∑ i : Fin l, n i) *
            ∏ i ∈ Finset.Icc 2 (l + 1), ((PowerSeries.X : PowerSeries R) ^ i) ^ (ν i))) := by
  have hid := sum_powerset_tail_powerSeries (b := b) ha
    (fun i : Fin l ↦ (PowerSeries.log R) ^ (n i)) hν_supp
  have hlog : ∀ s : Finset (Fin l),
      (∏ i ∈ s, (PowerSeries.log R) ^ (n i)) = (PowerSeries.log R) ^ (∑ i ∈ s, n i) :=
    fun s ↦ prod_pow_finset (PowerSeries.log R) s n
  simp_rw [hlog, prod_Icc_X_pow_eq hν_supp le_rfl] at hid ⊢
  refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun μ hμ ↦ ?_).trans hid
  have hμ_le : μ ≤ ν := (mem_tailSubseqFinset_iff hν_supp).mp hμ
  have htsub : ∀ i, ν i - μ i = (ν - μ) i := fun i ↦ (Finsupp.tsub_apply ν μ i).symm
  simp_rw [htsub]
  rw [prod_Icc_X_pow_eq hν_supp hμ_le, prod_Icc_X_pow_eq hν_supp tsub_le_self]

/-- Core subset and tail-composition binomial identity, proved by applying
`PowerSeries.constantCoeff` to `sum_powerset_iterate_powerSeries_derivative_prod`. -/
theorem subset_tail_binomial_identity {M a b : ℕ} (ha : 1 ≤ a) (x : ℕ → ℂ)
    {ν : ℕ →₀ ℕ} (hν_supp : ν.support ⊆ Finset.Icc 2 (M + 1)) :
    ∑ u ∈ (Finset.range M).powerset,
      ∑ μ ∈ tailSubseqFinset M ν,
        (∏ i ∈ Finset.Icc 2 (M + 1), ((ν i).choose (μ i) : ℂ)) *
          ((M - u.card + compTailSum (ν - μ) - 1).factorial : ℂ) *
          ((a : ℂ) * zChoose (∑ m ∈ Finset.range M \ u, x m)
            ((M : ℤ) - u.card - a - compTailWeight (ν - μ))) *
          (((u.card + compTailSum μ).factorial : ℂ) *
            zChoose (∑ m ∈ u, x m) ((u.card : ℤ) - b - compTailWeight μ)) =
      ((M + compTailSum ν).factorial : ℂ) *
        zChoose (∑ m ∈ Finset.range M, x m) ((M : ℤ) - a - b - compTailWeight ν) := by
  classical
  let g : Fin M → PowerSeries ℂ := fun m ↦ PowerSeries.binomialSeries ℂ (x m.1)
  have hid := congrArg PowerSeries.constantCoeff
    (sum_powerset_tail_powerSeries (b := b) ha g hν_supp)
  have hbin_sum : ∀ v : Finset (Fin M),
      (∏ i ∈ v, g i) = PowerSeries.binomialSeries ℂ (∑ i ∈ v, x i.1) := fun v ↦ by
    simp only [g, prod_binomialSeries_finset]
  have hrhs_arg : (∑ i : Fin M, x i.1) = ∑ m ∈ Finset.range M, x m :=
    (Finset.sum_fin_eq_sum_range (fun i : Fin M ↦ x i.1)).trans
      (Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm])
  have hrhs : PowerSeries.constantCoeff
      (((PowerSeries.derivative (R := ℂ))^[M + compTailSum ν])
        ((PowerSeries.X : PowerSeries ℂ) ^ a * (PowerSeries.X : PowerSeries ℂ) ^ b *
          ((∏ i : Fin M, g i) * (PowerSeries.X : PowerSeries ℂ) ^
            (compTailSum ν + compTailWeight ν)))) =
      ((M + compTailSum ν).factorial : ℂ) *
        zChoose (∑ m ∈ Finset.range M, x m) ((M : ℤ) - a - b - compTailWeight ν) := by
    rw [hbin_sum Finset.univ, hrhs_arg,
      show (PowerSeries.X : PowerSeries ℂ) ^ a * PowerSeries.X ^ b *
          (PowerSeries.binomialSeries ℂ (∑ m ∈ Finset.range M, x m) *
            PowerSeries.X ^ (compTailSum ν + compTailWeight ν)) =
        PowerSeries.X ^ (a + b + compTailSum ν + compTailWeight ν) *
          PowerSeries.binomialSeries ℂ (∑ m ∈ Finset.range M, x m) from by ring,
      constantCoeff_iterate_derivative_X_pow_mul_binomial]
    congr 2; push_cast; ring
  rw [hrhs, map_sum] at hid
  rw [← hid, ← Finset.sum_coe_sort (Finset.range M).powerset,
    ← Finset.sum_coe_sort (Finset.univ : Finset (Fin M)).powerset]
  symm
  refine Fintype.sum_equiv (powersetRangeEquivFinsetFin M) _ _ fun uF ↦ ?_
  let u : Finset ℕ := uF.1.map ⟨Fin.val, Fin.val_injective⟩
  change PowerSeries.constantCoeff (∑ μ ∈ tailSubseqFinset M ν, _) = ∑ μ ∈ tailSubseqFinset M ν, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ_le : μ ≤ ν := (mem_tailSubseqFinset_iff hν_supp).mp hμ
  have hu_card : u.card = uF.1.card := Finset.card_map _
  have hu_le : u.card ≤ M := by rw [hu_card]; exact (Finset.card_le_univ _).trans_eq (by simp)
  have hcomp_card : (Finset.univ \ uF.1).card = M - u.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hu_card]
  have hu_sum : ∑ i ∈ uF.1, x i.1 = ∑ m ∈ u, x m := by rw [Finset.sum_map]; rfl
  have hcomp_sum : ∑ i ∈ Finset.univ \ uF.1, x i.1 = ∑ m ∈ Finset.range M \ u, x m := by
    have hbij : Finset.range M \ u = (Finset.univ \ uF.1).map ⟨Fin.val, Fin.val_injective⟩ := by
      ext m; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and, u]
      refine ⟨fun ⟨hm, hnu⟩ ↦ ⟨⟨m, hm⟩, fun hm' ↦ hnu ⟨⟨m, hm⟩, hm', rfl⟩, rfl⟩, ?_⟩
      rintro ⟨⟨k, hk⟩, hkn, rfl⟩; exact ⟨hk, fun ⟨j, hj, hjk⟩ ↦ hkn (Fin.ext hjk ▸ hj)⟩
    rw [hbij, Finset.sum_map]; rfl
  have hR : PowerSeries.constantCoeff
      (((PowerSeries.derivative (R := ℂ))^[uF.1.card + compTailSum μ])
        ((PowerSeries.X : PowerSeries ℂ) ^ b *
          ((∏ i ∈ uF.1, g i) *
            (PowerSeries.X : PowerSeries ℂ) ^ (compTailSum μ + compTailWeight μ)))) =
      ((u.card + compTailSum μ).factorial : ℂ) *
        zChoose (∑ m ∈ u, x m) ((u.card : ℤ) - b - compTailWeight μ) := by
    rw [hbin_sum uF.1, hu_sum, ← hu_card,
      show (PowerSeries.X : PowerSeries ℂ) ^ b *
          (PowerSeries.binomialSeries ℂ (∑ m ∈ u, x m) *
            PowerSeries.X ^ (compTailSum μ + compTailWeight μ)) =
        PowerSeries.X ^ (b + compTailSum μ + compTailWeight μ) *
          PowerSeries.binomialSeries ℂ (∑ m ∈ u, x m) from by ring,
      constantCoeff_iterate_derivative_X_pow_mul_binomial]
    congr 2; push_cast; ring
  have hL : PowerSeries.constantCoeff
      (if uF.1 = Finset.univ ∧ ν - μ = 0 then (PowerSeries.X : PowerSeries ℂ) ^ a
        else ((PowerSeries.derivative (R := ℂ))^[(Finset.univ \ uF.1).card +
            compTailSum (ν - μ) - 1])
          (PowerSeries.C (a : ℂ) * (PowerSeries.X : PowerSeries ℂ) ^ (a - 1) *
            ((∏ i ∈ Finset.univ \ uF.1, g i) *
              (PowerSeries.X : PowerSeries ℂ) ^
                (compTailSum (ν - μ) + compTailWeight (ν - μ))))) =
      ((M - u.card + compTailSum (ν - μ) - 1).factorial : ℂ) *
        ((a : ℂ) * zChoose (∑ m ∈ Finset.range M \ u, x m)
          ((M : ℤ) - u.card - a - compTailWeight (ν - μ))) := by
    split_ifs with h0
    · obtain ⟨huU, hsub0⟩ := h0
      have huM : u.card = M := by rw [hu_card, huU, Finset.card_univ, Fintype.card_fin]
      have hW0 : compTailWeight (ν - μ) = 0 := by simp [hsub0, compTailWeight_def]
      rw [huM, hW0, Nat.cast_zero, show (M : ℤ) - M - (a : ℤ) - 0 = -(a : ℤ) by ring,
        zChoose_of_neg _ (by omega : -(a : ℤ) < 0)]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
      simp [pow_succ]
    · rw [hbin_sum, hcomp_sum, hcomp_card,
        show PowerSeries.C (a : ℂ) * (PowerSeries.X : PowerSeries ℂ) ^ (a - 1) *
            (PowerSeries.binomialSeries ℂ (∑ m ∈ Finset.range M \ u, x m) *
              PowerSeries.X ^ (compTailSum (ν - μ) + compTailWeight (ν - μ))) =
          PowerSeries.C (a : ℂ) *
            (PowerSeries.X ^ (a - 1 + compTailSum (ν - μ) + compTailWeight (ν - μ)) *
              PowerSeries.binomialSeries ℂ (∑ m ∈ Finset.range M \ u, x m)) from by ring,
        iterate_derivative_C_mul_ps, map_mul, PowerSeries.constantCoeff_C,
        constantCoeff_iterate_derivative_X_pow_mul_binomial]
      by_cases huM : u.card = M
      · have hSpos : 1 ≤ compTailSum (ν - μ) := by
          by_contra hlt; have hS0 : compTailSum (ν - μ) = 0 := by omega
          apply h0; refine ⟨?_, ?_⟩
          · exact Finset.eq_univ_of_card uF.1 (by rw [← hu_card, huM, Fintype.card_fin])
          · ext i; by_cases hi : i ∈ Finset.Icc 2 (M + 1)
            · have hle : (ν - μ) i ≤ compTailSum (ν - μ) := by
                rw [tailSubseq_sum_eq_Icc hν_supp tsub_le_self]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
              simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
            · have hν0 : ν i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hν_supp hs)
              simp [Finsupp.tsub_apply, hν0]
        rw [zChoose_of_neg _ (by omega), zChoose_of_neg _ (by omega), mul_zero, mul_zero,
          mul_zero]
      · have hexp : ((M - u.card + compTailSum (ν - μ) - 1 : ℕ) : ℤ) -
            ((a - 1 + compTailSum (ν - μ) + compTailWeight (ν - μ) : ℕ) : ℤ) =
            (M : ℤ) - u.card - a - compTailWeight (ν - μ) := by omega
        rw [hexp]; ring
  rw [← Nat.cast_prod, Nat.cast_smul_eq_nsmul, map_nsmul, map_mul, hL, hR, nsmul_eq_mul,
    Nat.cast_prod]
  dsimp only [powersetRangeEquivFinsetFin, Equiv.coe_fn_mk, u]; ring

end GeneratingSeries

/-! ### 3. Product identity for $F(x, r, a)$ -/

section ProductIdentity

private lemma sum_orderedSetPartition_one_c {H : Finset ℕ} (hH : 1 ≤ H.card) {K : Type*}
    [CommSemiring K] (g : Finset ℕ → K) :
    ∑ s : OrderedSetPartition H 1, ∏ i : Fin 1, g (s.parts i) = g H := by
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  let s₀ : OrderedSetPartition H 1 :=
    { parts := fun _ ↦ H, nonempty := fun _ ↦ hHne
      pairwiseDisjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      biUnion_eq := by simp
      min_strictMono := fun i j hij ↦ (lt_irrefl i (Subsingleton.elim i j ▸ hij)).elim }
  have huniq : ∀ s : OrderedSetPartition H 1, s = s₀ := fun s ↦ by
    apply OrderedSetPartition.ext; funext i; rw [Subsingleton.elim i 0]
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion] using
      s.biUnion_eq
  have : Unique (OrderedSetPartition H 1) := ⟨⟨s₀⟩, huniq⟩
  rw [Fintype.sum_unique, Fin.prod_univ_one, huniq default]

private lemma compSeqFinset_apply_zero {r : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ compSeqFinset r) :
    μ 0 = 0 := by
  by_contra h0
  exact absurd (Finset.mem_Icc.mp ((mem_compSeqFinset_iff.mp hμ).1
    (Finsupp.mem_support_iff.mpr h0))).1 (by omega)

private lemma erase_one_support_subset {r : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ compSeqFinset r) :
    (μ.erase 1).support ⊆ Finset.Icc 2 (r + 1) := fun i hi ↦ by
  rw [Finsupp.support_erase, Finset.mem_erase] at hi
  have hmem := Finset.mem_Icc.mp ((mem_compSeqFinset_iff.mp hμ).1 hi.2)
  exact Finset.mem_Icc.mpr ⟨by omega, hmem.2⟩

private lemma apply_one_compSeqFinset {r : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ compSeqFinset r) :
    μ 1 + compTailSum μ = r := by
  rw [apply_one_add_compTailSum (compSeqFinset_apply_zero hμ), (mem_compSeqFinset_iff.mp hμ).2]

private lemma prod_Icc_erase_one (c : ℕ → ℂ) (r : ℕ) (μ : ℕ →₀ ℕ) :
    ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ (μ.erase 1 i) / (((μ.erase 1 i).factorial : ℂ))) =
      ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) :=
  Finset.prod_congr rfl fun i hi ↦ by rw [Finsupp.erase_ne (by have := Finset.mem_Icc.mp hi; omega)]

private lemma prod_Icc_mono {c : ℕ → ℂ} {r R : ℕ} (hr : r ≤ R) {μ : ℕ →₀ ℕ}
    (hsupp : μ.support ⊆ Finset.Icc 2 (r + 1)) :
    ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) =
      ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := by
  symm; refine Finset.prod_subset (Finset.Icc_subset_Icc_right (by omega)) fun i _ hi ↦ ?_
  simp [Finsupp.notMem_support_iff.mp fun hs ↦ hi (hsupp hs)]

private noncomputable def tailFinset (R : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.univ : Finset (Finset.Icc 2 (R + 1) → Fin (R + 1))).image
    (fun f ↦ Finsupp.onFinset (Finset.Icc 2 (R + 1))
      (fun i ↦ if h : i ∈ Finset.Icc 2 (R + 1) then (f ⟨i, h⟩ : ℕ) else 0)
      (fun _ hi ↦ by by_contra hnot; simp [hnot] at hi))

private lemma mem_tailFinset_iff {R : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ tailFinset R ↔ μ.support ⊆ Finset.Icc 2 (R + 1) ∧ ∀ i, μ i ≤ R := by
  simp only [tailFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨hsupp, hle⟩ ↦ ⟨fun i ↦ ⟨μ i.1, Nat.lt_succ_of_le (hle i.1)⟩, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hi
      by_contra hnot; simp [hnot] at hi
    · rw [Finsupp.onFinset_apply]; split_ifs with hi
      exacts [Nat.le_of_lt_succ (f ⟨i, hi⟩).isLt, Nat.zero_le _]
  · ext j; rw [Finsupp.onFinset_apply]; split_ifs with hj
    exacts [rfl, (Finsupp.notMem_support_iff.mp fun hs ↦ hj (hsupp hs)).symm]

private lemma erase_one_mem_tailFinset {r R : ℕ} (hr : r ≤ R) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ compSeqFinset r) : μ.erase 1 ∈ tailFinset R := by
  rw [mem_tailFinset_iff]
  refine ⟨(erase_one_support_subset hμ).trans (Finset.Icc_subset_Icc_right (by omega)), fun i ↦ ?_⟩
  have hle : (μ.erase 1) i ≤ μ i := by by_cases hi : i = 1 <;> simp [hi, Finsupp.erase_ne]
  have hsum : μ i ≤ r := if hi : i ∈ μ.support then
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans_eq (mem_compSeqFinset_iff.mp hμ).2
    else by simp [Finsupp.notMem_support_iff.mp hi]
  omega

private lemma sum_compSeqFinset_eq_sum_tailFinset {r R : ℕ} (hr : r ≤ R)
    (g : (ℕ →₀ ℕ) → ℂ) (hg_erase : ∀ μ, g (μ.erase 1) = g μ)
    (hg_zero : ∀ μ, r < compTailWeight μ → g μ = 0) :
    ∑ μ ∈ compSeqFinset r, g μ = ∑ ν ∈ tailFinset R, g ν := by
  classical
  have h1 : ∑ μ ∈ compSeqFinset r, g μ =
      ∑ μ ∈ (compSeqFinset r).filter (fun μ ↦ compTailWeight μ ≤ r), g (μ.erase 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (compSeqFinset r) (fun μ ↦ compTailWeight μ ≤ r),
      Finset.sum_eq_zero fun μ hμ ↦ hg_zero μ (lt_of_not_ge (Finset.mem_filter.mp hμ).2), add_zero]
    exact Finset.sum_congr rfl fun μ _ ↦ (hg_erase μ).symm
  have h2 : ∑ ν ∈ tailFinset R, g ν =
      ∑ ν ∈ (tailFinset R).filter (fun ν ↦ compTailWeight ν ≤ r), g ν := by
    symm; rw [← Finset.sum_filter_add_sum_filter_not (tailFinset R)
      (fun ν ↦ compTailWeight ν ≤ r), Finset.sum_eq_zero fun ν hν ↦
        hg_zero ν (lt_of_not_ge (Finset.mem_filter.mp hν).2), add_zero]
  rw [h1, h2]
  refine Finset.sum_bij (fun μ _ ↦ μ.erase 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro μ hμ; rcases Finset.mem_filter.mp hμ with ⟨hμ_mem, hwt⟩
    exact Finset.mem_filter.mpr
      ⟨erase_one_mem_tailFinset hr hμ_mem, (compTailWeight_erase_one μ).symm ▸ hwt⟩
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    have hsum1 := apply_one_compSeqFinset (Finset.mem_filter.mp hμ₁).1
    have hsum2 := apply_one_compSeqFinset (Finset.mem_filter.mp hμ₂).1
    have hS : compTailSum μ₁ = compTailSum μ₂ := by
      rw [← compTailSum_erase_one μ₁, ← compTailSum_erase_one μ₂, heq]
    ext i; by_cases hi : i = 1
    · subst hi; omega
    · simpa [Finsupp.erase_ne hi] using DFunLike.congr_fun heq i
  · intro ν hν; rcases Finset.mem_filter.mp hν with ⟨hν_mem, hwt⟩
    rw [mem_tailFinset_iff] at hν_mem
    have hS : compTailSum ν ≤ r := (compTailSum_le_weight ν).trans hwt
    have h0 : ν 0 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
      have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
    have h1 : ν 1 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
      have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
    have hS_eq : compTailSum ν = ν.sum (fun _ v ↦ v) := by
      have h := apply_one_add_compTailSum h0; omega
    have hw1 : compTailWeight (Finsupp.single 1 (r - compTailSum ν)) = 0 := by
      rw [compTailWeight_def, Finsupp.sum_single_index (by simp)]; simp
    refine ⟨Finsupp.single 1 (r - compTailSum ν) + ν, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply compTailWeight_le_imp_mem_compSeqFinset (by simp [h0])
      · rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          ← hS_eq]; omega
      · rw [compTailWeight_add, hw1]; omega
    · rw [compTailWeight_add, hw1]; omega
    · ext i; by_cases hi : i = 1
      · subst hi; simp [h1]
      · simp [Finsupp.erase_ne hi, Finsupp.add_apply, Ne.symm hi]

private lemma taylorZeroCoeffF_eq_sum_tailFinset {r R : ℕ} (hr : r ≤ R)
    (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) {a : ℕ} (ha : 1 ≤ a) :
    taylorZeroCoeffF α c x r a =
      (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
        ∑ ν ∈ tailFinset R,
          (-1 : ℂ) ^ (r - compTailSum ν) *
            zChoose x ((r : ℤ) - compTailWeight ν - ((a : ℤ) - 1)) *
            ((r + compTailSum ν).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight ν - ((a : ℤ) - 1))) /
              (c 1) ^ (r + 1 + compTailSum ν)) *
            ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ)) := by
  rw [taylorZeroCoeffF_def]; congr 1
  let g : (ℕ →₀ ℕ) → ℂ := fun ν ↦
    (-1 : ℂ) ^ (r - compTailSum ν) *
      zChoose x ((r : ℤ) - compTailWeight ν - ((a : ℤ) - 1)) *
      ((r + compTailSum ν).factorial : ℂ) *
      (α.cpow (-((r : ℤ) - compTailWeight ν - ((a : ℤ) - 1))) /
        (c 1) ^ (r + 1 + compTailSum ν)) *
      ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ))
  have hclean : ∀ μ ∈ compSeqFinset r,
      (-1 : ℂ) ^ (μ 1) * zChoose x ((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1)) *
          ((r + compTailSum μ).factorial : ℂ) *
          (α.cpow (-((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1))) /
            (c 1) ^ (r + 1 + compTailSum μ)) *
          ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) = g μ := by
    intro μ hμ
    have h1 : μ 1 = r - compTailSum μ := by have := apply_one_compSeqFinset hμ; omega
    have hmono : ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) =
        ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := by
      rw [← prod_Icc_erase_one c R μ, prod_Icc_mono hr (erase_one_support_subset hμ),
        prod_Icc_erase_one]
    simp only [g, h1, hmono]
  rw [Finset.sum_congr rfl hclean]
  refine sum_compSeqFinset_eq_sum_tailFinset hr g
    (fun μ ↦ by simp only [g, compTailSum_erase_one, compTailWeight_erase_one, prod_Icc_erase_one])
    (fun μ hwt ↦ by
      simp only [g,
        zChoose_of_neg _ (by omega : (r : ℤ) - compTailWeight μ - ((a : ℤ) - 1) < 0),
        mul_zero, zero_mul])

private lemma taylorZeroCoeffFInt_eq_sum_tailFinset {r : ℤ} {R : ℕ} (hr : r ≤ R)
    (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) {a : ℕ} (ha : 1 ≤ a) :
    taylorZeroCoeffFInt α c x r a =
      (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
        ∑ ν ∈ tailFinset R,
          (-1 : ℂ) ^ (r.toNat - compTailSum ν) *
            zChoose x (r - compTailWeight ν - ((a : ℤ) - 1)) *
            ((r.toNat + compTailSum ν).factorial : ℂ) *
            (α.cpow (-(r - compTailWeight ν - ((a : ℤ) - 1))) /
              (c 1) ^ (r.toNat + 1 + compTailSum ν)) *
            ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ)) := by
  by_cases hneg : r < 0
  · rw [taylorZeroCoeffFInt_of_neg α c x hneg a, eq_comm, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [zChoose_of_neg _ (by omega : r - compTailWeight ν - ((a : ℤ) - 1) < 0), mul_zero,
      zero_mul, zero_mul, zero_mul]
  · lift r to ℕ using (not_lt.mp hneg)
    rw [taylorZeroCoeffFInt_ofNat, Int.toNat_natCast]
    exact taylorZeroCoeffF_eq_sum_tailFinset (by omega) α c x ha

private lemma zChoose_add_right_bound {B : ℕ} {a b : ℂ} {k : ℤ} (hkB : k ≤ B) :
    zChoose (a + b) k =
      ∑ j ∈ Finset.range (B + 1), zChoose a j * zChoose b (k - j) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk; rw [zChoose_natCast_right, ringChoose_add]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (B + 1) :=
      Finset.range_mono (by exact_mod_cast Nat.add_le_add_right (Int.ofNat_le.mp hkB) 1)
    rw [← Finset.sum_subset hsub (fun j _ hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [zChoose_of_neg _ (by omega : ((k : ℕ) : ℤ) - (j : ℤ) < 0), mul_zero])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zChoose_natCast_right, show (k : ℤ) - j = ((k - j : ℕ) : ℤ) from by omega,
      zChoose_natCast_right]
  · rw [zChoose_of_neg _ (lt_of_not_ge hk), eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hk_neg : k < 0 := lt_of_not_ge hk
    rw [zChoose_of_neg _ (by omega : k - (j : ℤ) < 0), mul_zero]

private lemma sum_tailFinset_split {R : ℕ} (f : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → ℂ) :
    ∑ ν ∈ tailFinset R, ∑ μ ∈ tailSubseqFinset R ν, f μ (ν - μ) =
      ∑ μ ∈ tailFinset R, ∑ μ' ∈ tailFinset R,
        if μ + μ' ∈ tailFinset R then f μ μ' else 0 := by
  classical
  let P := (tailFinset R).sigma (tailSubseqFinset R)
  let Q := ((tailFinset R) ×ˢ (tailFinset R)).filter (fun p ↦ p.1 + p.2 ∈ tailFinset R)
  have hlhs : ∑ ν ∈ tailFinset R, ∑ μ ∈ tailSubseqFinset R ν, f μ (ν - μ) =
      ∑ x ∈ P, f x.2 (x.1 - x.2) :=
    Finset.sum_sigma' (tailFinset R) (tailSubseqFinset R) (fun ν μ ↦ f μ (ν - μ))
  have hrhs : ∑ μ ∈ tailFinset R, ∑ μ' ∈ tailFinset R,
      (if μ + μ' ∈ tailFinset R then f μ μ' else 0) = ∑ p ∈ Q, f p.1 p.2 := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter (fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ p.1 + p.2 ∈ tailFinset R)
      (fun p ↦ f p.1 p.2)).symm
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
    have hx1' := mem_tailFinset_iff.mp hx1
    have hle : x.2 ≤ x.1 := (mem_tailSubseqFinset_iff hx1'.1).mp hx2
    have hsupp2 : x.2.support ⊆ Finset.Icc 2 (R + 1) := fun i hi ↦ hx1'.1
      (Finsupp.mem_support_iff.mpr fun h0 ↦
        Finsupp.mem_support_iff.mp hi (Nat.eq_zero_of_le_zero (h0 ▸ hle i)))
    have hsupp3 : (x.1 - x.2).support ⊆ Finset.Icc 2 (R + 1) := fun i hi ↦ hx1'.1
      (Finsupp.mem_support_iff.mpr fun h0 ↦
        Finsupp.mem_support_iff.mp hi (by simp [Finsupp.tsub_apply, h0]))
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      mem_tailFinset_iff.mpr ⟨hsupp2, fun i ↦ (hle i).trans (hx1'.2 i)⟩,
      mem_tailFinset_iff.mpr ⟨hsupp3, fun i ↦
        ((tsub_le_self : x.1 - x.2 ≤ x.1) i).trans (hx1'.2 i)⟩⟩,
      (add_tsub_cancel_of_le hle).symm ▸ hx1⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hle1 : x₁.2 ≤ x₁.1 := (mem_tailSubseqFinset_iff
      (mem_tailFinset_iff.mp (Finset.mem_sigma.mp hx₁).1).1).mp (Finset.mem_sigma.mp hx₁).2
    have hle2 : x₂.2 ≤ x₂.1 := (mem_tailSubseqFinset_iff
      (mem_tailFinset_iff.mp (Finset.mem_sigma.mp hx₂).1).1).mp (Finset.mem_sigma.mp hx₂).2
    have hfst : x₁.2 = x₂.2 := congrArg Prod.fst heq
    have hsnd : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
    have hx1_eq : x₁.1 = x₂.1 := by
      have a1 : x₁.1 = x₁.2 + (x₁.1 - x₁.2) := (add_tsub_cancel_of_le hle1).symm
      have a2 : x₂.1 = x₂.2 + (x₂.1 - x₂.2) := (add_tsub_cancel_of_le hle2).symm
      rw [a1, a2, hsnd, hfst]
    exact Sigma.ext hx1_eq (heq_of_eq hfst)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hsum⟩
    refine ⟨⟨p.1 + p.2, p.1⟩, Finset.mem_sigma.mpr
      ⟨hsum, (mem_tailSubseqFinset_iff (mem_tailFinset_iff.mp hsum).1).mpr le_self_add⟩, ?_⟩
    ext i <;> simp

private lemma prod_inv_factorial_mul_inv_factorial (c : ℕ → ℂ) (R : ℕ) {μ μ' ν : ℕ →₀ ℕ}
    (hadd : μ + μ' = ν) :
    (∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ' i / ((μ' i).factorial : ℂ))) *
        (∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) =
      (∏ i ∈ Finset.Icc 2 (R + 1), ((ν i).choose (μ i) : ℂ)) *
        ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : μ i + μ' i = ν i := by simpa using DFunLike.congr_fun hadd i
  have hch := Nat.choose_mul_factorial_mul_factorial (show μ i ≤ ν i by omega)
  rw [show ν i - μ i = μ' i by omega] at hch
  have hfac1 : ((μ i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((μ' i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((ν i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacC : ((ν i).choose (μ i) : ℂ) * ((μ' i).factorial : ℂ) * ((μ i).factorial : ℂ) =
      ((ν i).factorial : ℂ) := by exact_mod_cast (by linarith : (ν i).choose (μ i) *
        (μ' i).factorial * (μ i).factorial = (ν i).factorial)
  rw [show (c i ^ μ' i / (μ' i).factorial) * (c i ^ μ i / (μ i).factorial) =
      (c i ^ μ' i * c i ^ μ i) / (((μ' i).factorial : ℂ) * ((μ i).factorial : ℂ)) from by ring,
    ← pow_add, add_comm, hi]
  field_simp [hfac1, hfac2, hfac3]; linear_combination -(c i ^ ν i) * hfacC

private def subset_insert_range_equiv (M : ℕ) :
    (Finset.range M).powerset ≃ { w : Finset ℕ // w ⊆ Finset.range (M + 1) ∧ M ∈ w } where
  toFun u := ⟨insert M u.1, fun m hm ↦ by
    rcases Finset.mem_insert.mp hm with hmM | hm'
    · rw [hmM]; exact Finset.mem_range.mpr (Nat.lt_succ_self M)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt
        (Finset.mem_range.mp (Finset.mem_powerset.mp u.2 hm'))),
    Finset.mem_insert_self M _⟩
  invFun w := ⟨w.1.erase M, Finset.mem_powerset.mpr fun m hm ↦ by
    rcases Finset.mem_erase.mp hm with ⟨_, hmw⟩
    have hmM := Finset.mem_range.mp (w.2.1 hmw); exact Finset.mem_range.mpr (by omega)⟩
  left_inv u := Subtype.ext (Finset.erase_insert fun hm ↦
    (lt_irrefl M) (Finset.mem_range.mp (Finset.mem_powerset.mp u.2 hm)))
  right_inv w := Subtype.ext (Finset.insert_erase w.2.2)

private def finpartitionRangeCardEquiv (H : Finset ℕ) (k : ℕ) :
    { P : Finpartition (Finset.range H.card) // P.parts.card = k } ≃
      { P : Finpartition H // P.parts.card = k } :=
  let e := H.orderEmbOfFin rfl
  let mp (A : Finset ℕ) : Finset ℕ := (Finset.univ.filter fun q : Fin H.card ↦ (q : ℕ) ∈ A).image e
  let ump (B : Finset ℕ) : Finset ℕ := (Finset.univ.filter fun q : Fin H.card ↦ e q ∈ B).image
    Fin.val
  let hmp_ump : ∀ B ⊆ H, mp (ump B) = B := fun B hB ↦ by
    ext m; simp only [mp, ump, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨q, ⟨q', hq'B, hqq'⟩, heq⟩ ↦ heq ▸ (congrArg e (Fin.ext hqq'.symm)) ▸ hq'B,
      fun hm ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (Finset.range_orderEmbOfFin H rfl ▸ hB hm : m ∈ Set.range e)
    exact ⟨q, ⟨q, hm, rfl⟩, rfl⟩
  let hump_mp : ∀ A ⊆ Finset.range H.card, ump (mp A) = A := fun A hA ↦ by
    ext q; simp only [ump, mp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨q', ⟨q'', hq'', he⟩, hval⟩ ↦ by rw [← hval, ← e.injective he]; exact hq'',
      fun hq ↦ have hqlt := Finset.mem_range.mp (hA hq); ⟨⟨q, hqlt⟩, ⟨⟨q, hqlt⟩, hq, rfl⟩, rfl⟩⟩
  { toFun := fun P ↦
      ⟨{ parts := P.1.parts.image mp
         supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
           rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
           rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
           dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]; intro m hm1 hm2
           rcases Finset.mem_image.mp hm1 with ⟨q₁, hq₁, rfl⟩
           rcases Finset.mem_image.mp hm2 with ⟨q₂, hq₂, heq⟩
           rw [Finset.mem_filter] at hq₁ hq₂
           exact Finset.disjoint_left.mp (P.1.disjoint hA' hB' (fun h ↦ hAB (congrArg mp h)))
             hq₁.2 (e.injective heq ▸ hq₂.2)
         sup_parts := by
           rw [Finset.sup_image, Finset.sup_eq_biUnion]
           ext m; simp only [Function.comp_apply, id_eq, Finset.mem_biUnion, mp, Finset.mem_image,
             Finset.mem_filter, Finset.mem_univ, true_and]
           refine ⟨fun ⟨_, _, q, _, heq⟩ ↦ heq ▸ Finset.orderEmbOfFin_mem H rfl q, fun hm ↦ ?_⟩
           obtain ⟨q, rfl⟩ := (Finset.range_orderEmbOfFin H rfl ▸ hm : m ∈ Set.range e)
           obtain ⟨A, hA, hqA⟩ := P.1.exists_mem (Finset.mem_range.mpr q.isLt)
           exact ⟨A, hA, q, hqA, rfl⟩
         bot_notMem := fun h ↦ by
           rcases Finset.mem_image.mp h with ⟨A', hA', h0⟩
           rw [Finset.bot_eq_empty] at h0
           obtain ⟨q, hq⟩ := P.1.nonempty_of_mem_parts hA'
           have hqlt := Finset.mem_range.mp (P.1.le hA' hq)
           exact Finset.notMem_empty (e ⟨q, hqlt⟩) (by
             rw [← h0]; exact Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
               hq⟩)) },
       by rw [Finset.card_image_of_injOn (fun A hA B hB h ↦ by
         rw [← hump_mp A (P.1.le hA), ← hump_mp B (P.1.le hB), h]), P.2]⟩
    invFun := fun Q ↦
      ⟨{ parts := Q.1.parts.image ump
         supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
           rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
           rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
           dsimp only [Function.onFun, id_eq]; rw [Finset.disjoint_left]; intro q hq1 hq2
           rcases Finset.mem_image.mp hq1 with ⟨q₁, hq₁, rfl⟩
           rcases Finset.mem_image.mp hq2 with ⟨q₂, hq₂, heq⟩
           rw [Finset.mem_filter] at hq₁ hq₂
           exact Finset.disjoint_left.mp (Q.1.disjoint hA' hB' (fun h ↦ hAB (congrArg ump h)))
             hq₁.2 (Fin.ext heq ▸ hq₂.2)
         sup_parts := by
           rw [Finset.sup_image, Finset.sup_eq_biUnion]
           ext q; simp only [Function.comp_apply, id_eq, Finset.mem_biUnion, ump, Finset.mem_image,
             Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
           refine ⟨fun ⟨_, _, q', _, hval⟩ ↦ hval ▸ q'.isLt, fun hq ↦ ?_⟩
           obtain ⟨B, hB, hmB⟩ := Q.1.exists_mem (Finset.orderEmbOfFin_mem H rfl ⟨q, hq⟩)
           exact ⟨B, hB, ⟨q, hq⟩, hmB, rfl⟩
         bot_notMem := fun h ↦ by
           rcases Finset.mem_image.mp h with ⟨B', hB', h0⟩
           rw [Finset.bot_eq_empty] at h0
           obtain ⟨m, hm⟩ := Q.1.nonempty_of_mem_parts hB'
           obtain ⟨q, rfl⟩ := (Finset.range_orderEmbOfFin H rfl ▸ Q.1.le hB' hm : m ∈ Set.range e)
           exact Finset.notMem_empty (q : ℕ) (by
             rw [← h0]; exact Finset.mem_image_of_mem Fin.val
               (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)) },
       by rw [Finset.card_image_of_injOn (fun A hA B hB h ↦ by
         rw [← hmp_ump A (Q.1.le hA), ← hmp_ump B (Q.1.le hB), h]), Q.2]⟩
    left_inv := fun P ↦ Subtype.ext (Finpartition.ext (Finset.ext fun A ↦ by
      refine ⟨fun h ↦ ?_, fun hA ↦ Finset.mem_image.mpr
        ⟨mp A, Finset.mem_image_of_mem mp hA, hump_mp A (P.1.le hA)⟩⟩
      rcases Finset.mem_image.mp h with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨A', hA', rfl⟩
      rwa [hump_mp A' (P.1.le hA')]))
    right_inv := fun Q ↦ Subtype.ext (Finpartition.ext (Finset.ext fun B ↦ by
      refine ⟨fun h ↦ ?_, fun hB ↦ Finset.mem_image.mpr
        ⟨ump B, Finset.mem_image_of_mem ump hB, hmp_ump B (Q.1.le hB)⟩⟩
      rcases Finset.mem_image.mp h with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hA with ⟨B', hB', rfl⟩
      rwa [hmp_ump B' (Q.1.le hB')])) }

private lemma sum_orderEmb_and_partitions_eq {H : Finset ℕ} {k : ℕ} (α : LogSurface)
    (c : ℕ → ℂ) (x : ℕ → ℂ) :
    let x' : ℕ → ℂ := fun q ↦ if hq : q < H.card then x (H.orderEmbOfFin rfl ⟨q, hq⟩) else 0
    (∑ m ∈ H, x m = ∑ q ∈ Finset.range H.card, x' q) ∧
      (∑ t : OrderedSetPartition (Finset.range H.card) k, ∏ j : Fin k,
          taylorZeroCoeffF α c (∑ q ∈ t.parts j, x' q) ((t.parts j).card - 1) 1 =
        ∑ s : OrderedSetPartition H k, ∏ j : Fin k,
          taylorZeroCoeffF α c (∑ m ∈ s.parts j, x m) ((s.parts j).card - 1) 1) := by
  classical
  let e := H.orderEmbOfFin rfl
  let x' : ℕ → ℂ := fun q ↦ if hq : q < H.card then x (e ⟨q, hq⟩) else 0
  have hsum : ∑ m ∈ H, x m = ∑ q ∈ Finset.range H.card, x' q := by
    have hrange := (Finset.sum_fin_eq_sum_range (fun q : Fin H.card ↦ x (e q))).symm
    have hbij : H = Finset.univ.map ⟨fun q : Fin H.card ↦ e q, fun _ _ h ↦ e.injective h⟩ := by
      ext m; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hm ↦ by
        obtain ⟨q, rfl⟩ := (Finset.range_orderEmbOfFin H rfl ▸ hm : m ∈ Set.range e)
        exact ⟨q, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ Finset.orderEmbOfFin_mem H rfl q⟩
    change _ = ∑ q ∈ Finset.range H.card, if hq : q < H.card then x (e ⟨q, hq⟩) else 0
    rw [hrange]; nth_rw 1 [hbij]; rw [Finset.sum_map]; rfl
  refine ⟨hsum, ?_⟩
  let g1 : Finset ℕ → ℂ := fun A ↦ taylorZeroCoeffF α c (∑ q ∈ A, x' q) (A.card - 1) 1
  let g2 : Finset ℕ → ℂ := fun B ↦ taylorZeroCoeffF α c (∑ m ∈ B, x m) (B.card - 1) 1
  have hf1 : ∑ t : OrderedSetPartition (Finset.range H.card) k, ∏ j : Fin k, g1 (t.parts j) =
      ∑ P : { P : Finpartition (Finset.range H.card) // P.parts.card = k },
        ∏ A ∈ P.1.parts, g1 A :=
    Fintype.sum_equiv (orderedSetPartitionEquivFinpartition (Finset.range H.card) k) _ _
      fun t ↦ prod_parts_orderedSetPartitionEquivFinpartition t g1
  have hf2 : ∑ s : OrderedSetPartition H k, ∏ j : Fin k, g2 (s.parts j) =
      ∑ Q : { Q : Finpartition H // Q.parts.card = k }, ∏ B ∈ Q.1.parts, g2 B :=
    Fintype.sum_equiv (orderedSetPartitionEquivFinpartition H k) _ _
      fun s ↦ prod_parts_orderedSetPartitionEquivFinpartition s g2
  rw [hf1, hf2]
  refine Fintype.sum_equiv (finpartitionRangeCardEquiv H k) _ _ fun P ↦ ?_
  dsimp only [finpartitionRangeCardEquiv, Equiv.coe_fn_mk]
  rw [Finset.prod_image (fun A hA B hB h ↦ by
    have hmem : ∀ X Y : Finset ℕ, X ⊆ Finset.range H.card →
        (Finset.univ.filter fun q : Fin H.card ↦ (q : ℕ) ∈ X).image e =
        (Finset.univ.filter fun q : Fin H.card ↦ (q : ℕ) ∈ Y).image e → X ⊆ Y := by
      intro X Y hX hXY q hq
      have hm : e ⟨q, Finset.mem_range.mp (hX hq)⟩ ∈
          (Finset.univ.filter fun q' : Fin H.card ↦ (q' : ℕ) ∈ Y).image e :=
        hXY ▸ Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      rcases Finset.mem_image.mp hm with ⟨q', hq', he⟩
      have hq_eq : (q' : ℕ) = q := congrArg Fin.val (e.injective he)
      exact hq_eq ▸ (Finset.mem_filter.mp hq').2
    exact Finset.Subset.antisymm (hmem A B (P.1.le hA) h) (hmem B A (P.1.le hB) h.symm))]
  refine Finset.prod_congr rfl fun A hA ↦ ?_
  have hAsub := P.1.le hA
  let F := Finset.univ.filter fun q : Fin H.card ↦ (q : ℕ) ∈ A
  have hF_bij : A = F.image Fin.val := by
    ext q; simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hq ↦ ⟨⟨q, Finset.mem_range.mp (hAsub hq)⟩, hq, rfl⟩,
      fun ⟨q', hq', hval⟩ ↦ hval ▸ hq'⟩
  have hcard : (F.image e).card = A.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ e.injective h)]
    conv_rhs => rw [hF_bij, Finset.card_image_of_injective _ Fin.val_injective]
  have hsumA : ∑ m ∈ F.image e, x m = ∑ q ∈ A, x' q := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    conv_rhs => rw [hF_bij, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [x']
  change taylorZeroCoeffF α c (∑ q ∈ A, x' q) (A.card - 1) 1 =
    taylorZeroCoeffF α c (∑ m ∈ F.image e, x m) ((F.image e).card - 1) 1
  rw [hcard, hsumA]

private lemma pair_prod_ring_helper {aL bL P1 aR bR P2 c1 c2 c3 P12 z F CH : ℂ}
    (h : (aL * bL) * (aR * bR) = (c1 * (c2 * c3)) * z * F) (hP : P1 * P2 = CH * P12) :
    (aL * (bL * P1)) * (aR * (bR * P2)) = (c1 * (c2 * c3 * P12)) * z * F * CH := by
  calc (aL * (bL * P1)) * (aR * (bR * P2)) = ((aL * bL) * (aR * bR)) * (P1 * P2) := by ring
    _ = ((c1 * (c2 * c3)) * z * F) * (CH * P12) := by rw [h, hP]
    _ = (c1 * (c2 * c3 * P12)) * z * F * CH := by ring

private lemma prod_taylor_pair_eq {N k b : ℕ} (hk1 : 1 ≤ k) (α : LogSurface)
    (c : ℕ → ℂ) (x : ℕ → ℂ) {u : Finset ℕ} (hu : u ⊆ Finset.range N)
    {μ μ' : ℕ →₀ ℕ} (hμ : μ ∈ tailFinset N) (hμ' : μ' ∈ tailFinset N) :
    let commonPref : (ℕ →₀ ℕ) → ℂ := fun ν ↦
      (-(α.cpow (x N + ∑ m ∈ Finset.range N, x m)) / (k.factorial : ℂ)) *
        ((-1 : ℂ) ^ (N - compTailSum ν) *
          (α.cpow (-((N : ℤ) - compTailWeight ν - (k : ℤ))) /
            (c 1) ^ (N + 1 + compTailSum ν)) *
          ∏ i ∈ Finset.Icc 2 (N + 1), (c i ^ ν i / ((ν i).factorial : ℂ)))
    (-(α.cpow (∑ m ∈ Finset.range N \ u, x m) / ((k - 1).factorial : ℂ)) *
        ((-1 : ℂ) ^ (((N : ℤ) - u.card - 1).toNat - compTailSum μ') *
          zChoose (∑ m ∈ Finset.range N \ u, x m)
            ((N : ℤ) - u.card - 1 - compTailWeight μ' - ((k : ℤ) - 1)) *
          ((((N : ℤ) - u.card - 1).toNat + compTailSum μ').factorial : ℂ) *
          (α.cpow (-((N : ℤ) - u.card - 1 - compTailWeight μ' - ((k : ℤ) - 1))) /
            (c 1) ^ (((N : ℤ) - u.card - 1).toNat + 1 + compTailSum μ')) *
          ∏ i ∈ Finset.Icc 2 (N + 1), (c i ^ μ' i / ((μ' i).factorial : ℂ)))) *
      (-(α.cpow (x N + ∑ m ∈ u, x m) / 1) *
        ((-1 : ℂ) ^ (u.card - compTailSum μ) * zChoose (x N) b *
          zChoose (∑ m ∈ u, x m) ((u.card : ℤ) - b - compTailWeight μ) *
          ((u.card + compTailSum μ).factorial : ℂ) *
          (α.cpow (-((u.card : ℤ) - compTailWeight μ)) /
            (c 1) ^ (u.card + 1 + compTailSum μ)) *
          ∏ i ∈ Finset.Icc 2 (N + 1), (c i ^ μ i / ((μ i).factorial : ℂ)))) =
      if μ + μ' ∈ tailFinset N then
        commonPref (μ + μ') * zChoose (x N) b *
          (((N - u.card + compTailSum μ' - 1).factorial : ℂ) *
            ((k : ℂ) * zChoose (∑ m ∈ Finset.range N \ u, x m)
              ((N : ℤ) - u.card - k - compTailWeight μ')) *
            (((u.card + compTailSum μ).factorial : ℂ) *
              zChoose (∑ m ∈ u, x m) ((u.card : ℤ) - b - compTailWeight μ))) *
          (∏ i ∈ Finset.Icc 2 (N + 1), (((μ + μ') i).choose (μ i) : ℂ))
      else 0 := by
  intro commonPref
  have hu_le : u.card ≤ N := (Finset.card_le_card hu).trans_eq (by simp)
  by_cases hsum_in : μ + μ' ∈ tailFinset N
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hsum_in hc)]
    by_cases hwt_mu : u.card < compTailWeight μ
    · simp [zChoose_of_neg _ (by omega : (u.card : ℤ) - b - compTailWeight μ < 0)]
    · by_cases hwt_mu' : (N : ℤ) - u.card - k - compTailWeight μ' < 0
      · simp [zChoose_of_neg _ (by omega : (N : ℤ) - u.card - k - compTailWeight μ' < 0),
          zChoose_of_neg _
            (by omega : (N : ℤ) - u.card - 1 - compTailWeight μ' - ((k : ℤ) - 1) < 0)]
      · have hS_mu : compTailSum μ ≤ u.card := (compTailSum_le_weight μ).trans (not_lt.mp hwt_mu)
        have hS_mu' : compTailSum μ' ≤ N - u.card - k := (compTailSum_le_weight μ').trans (by omega)
        have hS_add := compTailSum_add μ μ'; have hW_add := compTailWeight_add μ μ'
        have hpow_neg1 : (-1 : ℂ) ^ (((N : ℤ) - u.card - 1).toNat - compTailSum μ') *
            (-1 : ℂ) ^ (u.card - compTailSum μ) = -((-1 : ℂ) ^ (N - compTailSum (μ + μ'))) := by
          have hexp : ((N : ℤ) - u.card - 1).toNat - compTailSum μ' +
              (u.card - compTailSum μ) + 1 = N - compTailSum (μ + μ') := by omega
          rw [← pow_add, ← hexp, pow_succ]; ring
        have hpow_neg1' : (-1 : ℂ) ^ (N - compTailSum (μ + μ')) =
            -((-1 : ℂ) ^ (((N : ℤ) - u.card - 1).toNat - compTailSum μ') *
              (-1 : ℂ) ^ (u.card - compTailSum μ)) := by rw [hpow_neg1]; ring
        have hcpow1 : α.cpow (∑ m ∈ Finset.range N \ u, x m) * α.cpow (x N + ∑ m ∈ u, x m) =
            α.cpow (x N + ∑ m ∈ Finset.range N, x m) := by
          rw [← α.cpow_add, ← Finset.sum_sdiff hu]; congr 1; ring
        have hcpow2 :
            α.cpow (-((N : ℤ) - u.card - 1 - compTailWeight μ' - ((k : ℤ) - 1))) *
                α.cpow (-((u.card : ℤ) - compTailWeight μ)) =
              α.cpow (-((N : ℤ) - compTailWeight (μ + μ') - (k : ℤ))) := by
          rw [← α.cpow_add, hW_add]; congr 1; push_cast; ring
        have hfac_k : (k : ℂ) * ((k - 1).factorial : ℂ) = (k.factorial : ℂ) := by
          exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
        have hc1_pow : (c 1) ^ (((N : ℤ) - u.card - 1).toNat + 1 + compTailSum μ') *
            (c 1) ^ (u.card + 1 + compTailSum μ) = (c 1) ^ (N + 1 + compTailSum (μ + μ')) := by
          rw [← pow_add, hS_add]; congr 1; omega
        have htoNat_sub : ((N : ℤ) - u.card - 1).toNat + compTailSum μ' =
            N - u.card + compTailSum μ' - 1 := by omega
        have hz_sub : ((N : ℤ) - u.card - 1 - compTailWeight μ' - ((k : ℤ) - 1)) =
            (N : ℤ) - u.card - k - compTailWeight μ' := by ring
        have hk_inv : (((k - 1).factorial : ℂ))⁻¹ = (k : ℂ) * (k.factorial : ℂ)⁻¹ := by
          rw [← hfac_k, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
        simp only [commonPref, div_eq_mul_inv]
        rw [htoNat_sub, ← hcpow2, hz_sub, hpow_neg1', ← hcpow1]
        refine pair_prod_ring_helper ?_
          (by simpa only [div_eq_mul_inv] using prod_inv_factorial_mul_inv_factorial c N rfl)
        rw [← hc1_pow, mul_inv, hk_inv]; ring
  · rw [ite_eq_right hsum_in]
    have hbig : N + 1 ≤ compTailWeight μ + compTailWeight μ' := by
      rw [← compTailWeight_add μ μ']; by_contra hlt
      have hsupp : (μ + μ').support ⊆ Finset.Icc 2 (N + 1) :=
        Finsupp.support_add.trans (Finset.union_subset (mem_tailFinset_iff.mp hμ).1
          (mem_tailFinset_iff.mp hμ').1)
      refine hsum_in (mem_tailFinset_iff.mpr ⟨hsupp, fun i ↦ ?_⟩)
      by_cases hi : i ∈ Finset.Icc 2 (N + 1)
      · have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hs : (if 2 ≤ i then (i - 1) * (μ + μ') i else 0) ≤ compTailWeight (μ + μ') := by
          rw [compTailWeight_def, Finsupp.sum]
          by_cases hmem : i ∈ (μ + μ').support
          · exact Finset.single_le_sum (f := fun a ↦ if 2 ≤ a then (a - 1) * (μ + μ') a else 0)
              (fun _ _ ↦ Nat.zero_le _) hmem
          · simp [Finsupp.notMem_support_iff.mp hmem]
        simp only [hi2, ↓reduceIte] at hs
        have := Nat.le_mul_of_pos_left ((μ + μ') i) (by omega : 0 < i - 1); omega
      · have h0 : (μ + μ') i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hsupp hs)
        omega
    by_cases hwt_mu : u.card < compTailWeight μ
    · simp [zChoose_of_neg _ (by omega : (u.card : ℤ) - b - compTailWeight μ < 0)]
    · simp [zChoose_of_neg _
        (by omega : (N : ℤ) - u.card - 1 - compTailWeight μ' - ((k : ℤ) - 1) < 0)]

private lemma prod_taylor_step {N k : ℕ} (hk1 : 1 ≤ k)
    (α : LogSurface) (c : ℕ → ℂ) (x : ℕ → ℂ)
    (hih : ∀ H : Finset ℕ, H.card ≤ N → k ≤ H.card →
      ∑ s : OrderedSetPartition H k, ∏ j : Fin k,
          taylorZeroCoeffF α c (∑ m ∈ s.parts j, x m) ((s.parts j).card - 1) 1 =
        taylorZeroCoeffF α c (∑ m ∈ H, x m) (H.card - 1) k) :
    ∑ s : OrderedSetPartition (Finset.range (N + 1)) (k + 1), ∏ i : Fin (k + 1),
        taylorZeroCoeffF α c (∑ m ∈ s.parts i, x m) ((s.parts i).card - 1) 1 =
      taylorZeroCoeffF α c (∑ m ∈ Finset.range (N + 1), x m) N (k + 1) := by
  rw [sum_prod_orderedSetPartition_range_succ (N := N) (k := k)
    (fun S ↦ taylorZeroCoeffF α c (∑ m ∈ S, x m) (S.card - 1) 1)]
  have hlhs_equiv :
      ∑ w ∈ (Finset.range (N + 1)).powerset.filter (N ∈ ·),
          taylorZeroCoeffF α c (∑ m ∈ w, x m) (w.card - 1) 1 *
            ∑ t : OrderedSetPartition (Finset.range (N + 1) \ w) k,
              ∏ j : Fin k, taylorZeroCoeffF α c (∑ m ∈ t.parts j, x m) ((t.parts j).card - 1) 1 =
        ∑ u ∈ (Finset.range N).powerset,
          taylorZeroCoeffFInt α c (∑ m ∈ Finset.range N \ u, x m) ((N : ℤ) - u.card - 1) k *
            taylorZeroCoeffF α c (x N + ∑ m ∈ u, x m) u.card 1 := by
    rw [← Finset.sum_coe_sort ((Finset.range (N + 1)).powerset.filter (N ∈ ·)),
      ← Finset.sum_coe_sort (Finset.range N).powerset]; symm
    refine Fintype.sum_equiv ((subset_insert_range_equiv N).trans
      (Equiv.subtypeEquivRight fun w ↦ by simp [Finset.mem_powerset]).symm) _ _ fun u ↦ ?_
    have hu_le : u.1.card ≤ N :=
      (Finset.card_le_card (Finset.mem_powerset.mp u.2)).trans_eq (by simp)
    have hNu : N ∉ u.1 := fun hm ↦
      (lt_irrefl N) (Finset.mem_range.mp (Finset.mem_powerset.mp u.2 hm))
    have hsdiff_eq : Finset.range (N + 1) \ insert N u.1 = Finset.range N \ u.1 := by
      ext m; by_cases hm : m ∈ u.1 <;> simp [hm]; omega
    have hsdiff_card : (Finset.range N \ u.1).card = N - u.1.card :=
      (Finset.card_sdiff_of_subset (Finset.mem_powerset.mp u.2)).trans (by simp)
    change taylorZeroCoeffFInt α c (∑ m ∈ Finset.range N \ u.1, x m) ((N : ℤ) - u.1.card - 1) k *
        taylorZeroCoeffF α c (x N + ∑ m ∈ u.1, x m) u.1.card 1 =
      taylorZeroCoeffF α c (∑ m ∈ insert N u.1, x m) ((insert N u.1).card - 1) 1 *
        ∑ t : OrderedSetPartition (Finset.range (N + 1) \ insert N u.1) k,
          ∏ j : Fin k, taylorZeroCoeffF α c (∑ m ∈ t.parts j, x m) ((t.parts j).card - 1) 1
    rw [hsdiff_eq, Finset.card_insert_of_notMem hNu, Nat.add_sub_cancel, Finset.sum_insert hNu,
      mul_comm]; congr 1
    by_cases hk_le : k ≤ (Finset.range N \ u.1).card
    · have hk_n : k ≤ N - u.1.card := hsdiff_card ▸ hk_le
      rw [taylorZeroCoeffFInt_def, ite_eq_right (by omega),
        show ((N : ℤ) - u.1.card - 1).toNat = (Finset.range N \ u.1).card - 1 by omega]
      exact (hih (Finset.range N \ u.1) (by rw [hsdiff_card]; omega) hk_le).symm
    · have : IsEmpty (OrderedSetPartition (Finset.range N \ u.1) k) :=
        OrderedSetPartition.isEmpty_of_card_lt (lt_of_not_ge hk_le)
      have hk_n : ¬ k ≤ N - u.1.card := hsdiff_card ▸ hk_le
      rw [Fintype.sum_empty]
      by_cases huN : u.1.card = N
      · exact taylorZeroCoeffFInt_of_neg α c _ (show (N : ℤ) - u.1.card - 1 < 0 by omega) k
      · rw [taylorZeroCoeffFInt_def, ite_eq_right (by omega),
          show ((N : ℤ) - u.1.card - 1).toNat = N - u.1.card - 1 by omega]
        exact taylorZeroCoeffF_of_lt α c _ (show N - u.1.card - 1 + 1 < k by omega)
  let commonPref : (ℕ →₀ ℕ) → ℂ := fun ν ↦
    (-(α.cpow (x N + ∑ m ∈ Finset.range N, x m)) / (k.factorial : ℂ)) *
      ((-1 : ℂ) ^ (N - compTailSum ν) *
        (α.cpow (-((N : ℤ) - compTailWeight ν - (k : ℤ))) / (c 1) ^ (N + 1 + compTailSum ν)) *
        ∏ i ∈ Finset.Icc 2 (N + 1), (c i ^ ν i / ((ν i).factorial : ℂ)))
  have hrhs_b :
      taylorZeroCoeffF α c (∑ m ∈ Finset.range (N + 1), x m) N (k + 1) =
        ∑ b ∈ Finset.range (N + 1), ∑ ν ∈ tailFinset N,
          commonPref ν * zChoose (x N) b * (((N + compTailSum ν).factorial : ℂ) *
            zChoose (∑ m ∈ Finset.range N, x m) ((N : ℤ) - k - b - compTailWeight ν)) := by
    rw [taylorZeroCoeffF_eq_sum_tailFinset (r := N) (R := N) le_rfl α c _ (by omega : 1 ≤ k + 1),
      Finset.sum_range_succ x N, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hcast2 : ((N : ℤ) - compTailWeight ν - (((k + 1 : ℕ) : ℤ) - 1)) =
        (N : ℤ) - compTailWeight ν - (k : ℤ) := by omega
    have hcpow_eq :
        α.cpow (-((N : ℤ) - compTailWeight ν - (((k + 1 : ℕ) : ℤ) - 1))) =
          α.cpow (-((N : ℤ) - compTailWeight ν - (k : ℤ))) :=
      congr_arg α.cpow (by push_cast; ring)
    rw [show ((k + 1 - 1 : ℕ).factorial : ℂ) = (k.factorial : ℂ) by rw [Nat.add_sub_cancel],
      add_comm (∑ m ∈ Finset.range N, x m) (x N), hcast2, hcpow_eq,
      zChoose_add_right_bound (by omega : (N : ℤ) - compTailWeight ν - (k : ℤ) ≤ N)
        (a := x N) (b := ∑ m ∈ Finset.range N, x m)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (N : ℤ) - compTailWeight ν - k - b = (N : ℤ) - k - b - compTailWeight ν by ring]
    simp only [commonPref]; ring
  let lhsFactor : Finset ℕ → ℕ → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → ℂ := fun u b μ μ' ↦
    ((N - u.card + compTailSum μ' - 1).factorial : ℂ) *
      ((k : ℂ) * zChoose (∑ m ∈ Finset.range N \ u, x m)
        ((N : ℤ) - u.card - k - compTailWeight μ')) *
      (((u.card + compTailSum μ).factorial : ℂ) *
        zChoose (∑ m ∈ u, x m) ((u.card : ℤ) - b - compTailWeight μ))
  have hterm_u : ∀ u ∈ (Finset.range N).powerset,
      taylorZeroCoeffFInt α c (∑ m ∈ Finset.range N \ u, x m) ((N : ℤ) - u.card - 1) k *
        taylorZeroCoeffF α c (x N + ∑ m ∈ u, x m) u.card 1 =
      ∑ b ∈ Finset.range (N + 1), ∑ μ ∈ tailFinset N, ∑ μ' ∈ tailFinset N,
        if μ + μ' ∈ tailFinset N then
          commonPref (μ + μ') * zChoose (x N) b * lhsFactor u b μ μ' *
            (∏ i ∈ Finset.Icc 2 (N + 1), (((μ + μ') i).choose (μ i) : ℂ))
        else 0 := by
    intro u hu
    have hu_sub := Finset.mem_powerset.mp hu
    have hu_le : u.card ≤ N := (Finset.card_le_card hu_sub).trans_eq (by simp)
    rw [taylorZeroCoeffFInt_eq_sum_tailFinset (r := (N : ℤ) - u.card - 1) (R := N)
        (by omega) α c (∑ m ∈ Finset.range N \ u, x m) hk1,
      taylorZeroCoeffF_eq_sum_tailFinset (r := u.card) (R := N) hu_le α c
        (x N + ∑ m ∈ u, x m) le_rfl]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Int.cast_one, sub_self, sub_zero]
    have hsum_R :
        (∑ μ ∈ tailFinset N, (-1 : ℂ) ^ (u.card - compTailSum μ) *
            zChoose (x N + ∑ m ∈ u, x m) ((u.card : ℤ) - compTailWeight μ) *
            ((u.card + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((u.card : ℤ) - compTailWeight μ)) / (c 1) ^ (u.card + 1 + compTailSum μ)) *
            ∏ i ∈ Finset.Icc 2 (N + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) =
          ∑ b ∈ Finset.range (N + 1), ∑ μ ∈ tailFinset N,
            (-1 : ℂ) ^ (u.card - compTailSum μ) * zChoose (x N) b *
              zChoose (∑ m ∈ u, x m) ((u.card : ℤ) - b - compTailWeight μ) *
              ((u.card + compTailSum μ).factorial : ℂ) *
              (α.cpow (-((u.card : ℤ) - compTailWeight μ)) /
                (c 1) ^ (u.card + 1 + compTailSum μ)) *
              ∏ i ∈ Finset.Icc 2 (N + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [zChoose_add_right_bound (by omega : (u.card : ℤ) - compTailWeight μ ≤ N)
        (a := x N) (b := ∑ m ∈ u, x m)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (u.card : ℤ) - compTailWeight μ - (b : ℤ) =
          (u.card : ℤ) - (b : ℤ) - compTailWeight μ by ring]; ring
    rw [hsum_R]; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun μ hμ ↦
      Finset.sum_congr rfl fun μ' hμ' ↦ ?_
    have hp := prod_taylor_pair_eq (b := b) hk1 α c x hu_sub hμ hμ'
    dsimp only at hp; dsimp only [commonPref, lhsFactor]
    simp only [neg_div, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hp ⊢
    rw [← hp]
  have hlhs_b :
      ∑ u ∈ (Finset.range N).powerset,
          taylorZeroCoeffFInt α c (∑ m ∈ Finset.range N \ u, x m) ((N : ℤ) - u.card - 1) k *
            taylorZeroCoeffF α c (x N + ∑ m ∈ u, x m) u.card 1 =
        ∑ b ∈ Finset.range (N + 1), ∑ ν ∈ tailFinset N, commonPref ν * zChoose (x N) b *
          ∑ u ∈ (Finset.range N).powerset, ∑ μ ∈ tailSubseqFinset N ν,
            (∏ i ∈ Finset.Icc 2 (N + 1), ((ν i).choose (μ i) : ℂ)) * lhsFactor u b μ (ν - μ) := by
    rw [Finset.sum_congr rfl hterm_u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hswap : ∀ u, (∑ μ ∈ tailFinset N, ∑ μ' ∈ tailFinset N,
          if μ + μ' ∈ tailFinset N then
            commonPref (μ + μ') * zChoose (x N) b * lhsFactor u b μ μ' *
              (∏ i ∈ Finset.Icc 2 (N + 1), (((μ + μ') i).choose (μ i) : ℂ))
          else 0) =
        ∑ ν ∈ tailFinset N, ∑ μ ∈ tailSubseqFinset N ν,
          (commonPref ν * zChoose (x N) b) *
            ((∏ i ∈ Finset.Icc 2 (N + 1), ((ν i).choose (μ i) : ℂ)) *
              lhsFactor u b μ (ν - μ)) := fun u ↦ by
      rw [← sum_tailFinset_split (R := N) (fun μ μ' ↦
        commonPref (μ + μ') * zChoose (x N) b * lhsFactor u b μ μ' *
          (∏ i ∈ Finset.Icc 2 (N + 1), (((μ + μ') i).choose (μ i) : ℂ)))]
      refine Finset.sum_congr rfl fun ν hν ↦ Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hle := (mem_tailSubseqFinset_iff (mem_tailFinset_iff.mp hν).1).mp hμ
      rw [add_tsub_cancel_of_le hle]; ring
    rw [Finset.sum_congr rfl fun u _ ↦ hswap u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  rw [hlhs_equiv, hrhs_b, hlhs_b]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun ν hν ↦ ?_
  have hst : ∑ u ∈ (Finset.range N).powerset, ∑ μ ∈ tailSubseqFinset N ν,
      (∏ i ∈ Finset.Icc 2 (N + 1), ((ν i).choose (μ i) : ℂ)) * lhsFactor u b μ (ν - μ) =
      ((N + compTailSum ν).factorial : ℂ) *
        zChoose (∑ m ∈ Finset.range N, x m) ((N : ℤ) - k - b - compTailWeight ν) := by
    simpa only [lhsFactor, mul_assoc] using
      subset_tail_binomial_identity (M := N) (a := k) (b := b) hk1 x
        (mem_tailFinset_iff.mp hν).1
  rw [hst]

private lemma sum_orderedSetPartition_prod_taylorZeroCoeffF_aux :
    ∀ M : ℕ, ∀ (H : Finset ℕ) (a : ℕ), H.card ≤ M → 1 ≤ a → a ≤ H.card →
      ∀ (α : LogSurface) (c : ℕ → ℂ) (x : ℕ → ℂ),
        ∑ s : OrderedSetPartition H a, ∏ i : Fin a,
            taylorZeroCoeffF α c (∑ m ∈ s.parts i, x m) ((s.parts i).card - 1) 1 =
          taylorZeroCoeffF α c (∑ m ∈ H, x m) (H.card - 1) a
  | 0, H, a, hHM, ha, haH, _, _, _ => by omega
  | M + 1, H, a, hHM, ha, haH, α, c, x => by
    by_cases ha1 : a = 1
    · subst ha1
      exact sum_orderedSetPartition_one_c (by omega)
        (fun S ↦ taylorZeroCoeffF α c (∑ m ∈ S, x m) (S.card - 1) 1)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      have hk1 : 1 ≤ k := by omega
      obtain ⟨N, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : H.card ≠ 0)
      let x' : ℕ → ℂ := fun q ↦ if hq : q < H.card then x (H.orderEmbOfFin rfl ⟨q, hq⟩) else 0
      obtain ⟨hsum, hpart⟩ := sum_orderEmb_and_partitions_eq (k := k + 1) α c x
      rw [← hpart, hsum]
      change ∑ t : OrderedSetPartition (Finset.range H.card) (k + 1), ∏ j : Fin (k + 1),
          taylorZeroCoeffF α c (∑ q ∈ t.parts j, x' q) ((t.parts j).card - 1) 1 =
        taylorZeroCoeffF α c (∑ q ∈ Finset.range H.card, x' q) (H.card - 1) (k + 1)
      rw [hN_eq, Nat.succ_sub_one]
      exact prod_taylor_step hk1 α c x'
        fun H' hH' hkH' ↦ sum_orderedSetPartition_prod_taylorZeroCoeffF_aux M H' k
          (by omega) hk1 hkH' α c x'

/-- General finite-set form of the product identity for Taylor coefficient building blocks:
for `1 ≤ a ≤ H.card`,
$$\sum_{s \in S(H, a)} \prod_{i=1}^a F\Bigl(\sum_{m \in s_i} x_m, |s_i| - 1, 1\Bigr) =
  F\Bigl(\sum_{m \in H} x_m, |H| - 1, a\Bigr).$$ -/
theorem sum_orderedSetPartition_prod_taylorZeroCoeffF {H : Finset ℕ} {a : ℕ}
    (ha : 1 ≤ a) (haH : a ≤ H.card) (α : LogSurface) (c : ℕ → ℂ) (x : ℕ → ℂ) :
    ∑ s : OrderedSetPartition H a, ∏ i : Fin a,
        taylorZeroCoeffF α c (∑ m ∈ s.parts i, x m) ((s.parts i).card - 1) 1 =
      taylorZeroCoeffF α c (∑ m ∈ H, x m) (H.card - 1) a :=
  sum_orderedSetPartition_prod_taylorZeroCoeffF_aux H.card H a le_rfl ha haH α c x

/-- Standard `[1, M]` interval form of the product identity over `setPartitionsNat M a`. -/
theorem sum_setPartitionsNat_prod_taylorZeroCoeffF {M a : ℕ}
    (ha : 1 ≤ a) (haM : a ≤ M) (α : LogSurface) (c : ℕ → ℂ) (x : ℕ → ℂ) :
    ∑ s : setPartitionsNat M a, ∏ i : Fin a,
        taylorZeroCoeffF α c (∑ m ∈ s.parts i, x m) ((s.parts i).card - 1) 1 =
      taylorZeroCoeffF α c (∑ i ∈ Finset.Icc 1 M, x i) (M - 1) a := by
  have haH : a ≤ (Finset.Icc 1 M).card := by simpa [Nat.card_Icc] using haM
  simpa [Nat.card_Icc] using sum_orderedSetPartition_prod_taylorZeroCoeffF ha haH α c x

/-- `Finset.range M` form of the product identity over `setPartitionsFin M a`. -/
theorem sum_setPartitionsFin_prod_taylorZeroCoeffF {M a : ℕ}
    (ha : 1 ≤ a) (haM : a ≤ M) (α : LogSurface) (c : ℕ → ℂ) (x : ℕ → ℂ) :
    ∑ s : setPartitionsFin M a, ∏ i : Fin a,
        taylorZeroCoeffF α c (∑ m ∈ s.parts i, x m) ((s.parts i).card - 1) 1 =
      taylorZeroCoeffF α c (∑ m ∈ Finset.range M, x m) (M - 1) a := by
  have haH : a ≤ (Finset.range M).card := by simpa using haM
  simpa using sum_orderedSetPartition_prod_taylorZeroCoeffF ha haH α c x

/-- Multiset-partition specialization of the product identity for `I : List (Fin d)` and
`multisetPartOfSetPart I s i`, when `1 ≤ a ≤ I.length`. -/
theorem sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset {d : ℕ} (I : List (Fin d)) {a : ℕ}
    (ha : 1 ≤ a) (haI : a ≤ I.length) (α : LogSurface) (c : ℕ → ℂ) (γ : Fin d → ℂ) :
    ∑ s : setPartitionsFin I.length a, ∏ i : Fin a,
        taylorZeroCoeffF α c ((multisetPartOfSetPart I s i).map γ).sum
          ((multisetPartOfSetPart I s i).length - 1) 1 =
      taylorZeroCoeffF α c (I.map γ).sum (I.length - 1) a := by
  let x : ℕ → ℂ := fun q ↦ if hq : q < I.length then γ (I[q]'hq) else 0
  have hsum_L : ∀ L : List (Fin d), (L.map γ).sum =
      ∑ m ∈ Finset.range L.length, if h : m < L.length then γ (L[m]'h) else 0 := by
    intro L; induction L with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_comm (γ b)]
      congr 1; rw [ih]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm; simp [hm']
  have hpart : ∀ (s : setPartitionsFin I.length a) (i : Fin a),
      ((multisetPartOfSetPart I s i).map γ).sum = ∑ m ∈ s.parts i, x m := fun s i ↦ by
    rw [multisetPartOfSetPart_def, List.map_map]
    have hmap : ∀ (L : List ℕ) (hL : ∀ j ∈ L, j < I.length),
        (L.attach.map (γ ∘ fun ⟨j, hj⟩ ↦ I[j]'(hL j hj))).sum = (L.map x).sum := by
      intro L hL; induction L with
      | nil => rfl
      | cons j rest ih =>
        have hj : j < I.length := hL j (by simp)
        simp only [List.attach_cons, List.map_cons, List.map_map, List.sum_cons,
          Function.comp_apply]
        have hx_j : γ I[j] = x j := by simp [x, hj]
        rw [hx_j]; exact congrArg (x j + ·) (ih fun k hk ↦ hL k (by simp [hk]))
    rw [hmap ((s.parts i).sort (· ≤ ·))
      (fun j hj ↦ Finset.mem_range.mp (s.subset i ((Finset.mem_sort (· ≤ ·)).mp hj)))]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    exact (Finset.sum_eq_multiset_sum (s.parts i) x).symm
  rw [hsum_L I, ← sum_setPartitionsFin_prod_taylorZeroCoeffF ha haI α c x]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hpart s i, length_multisetPartOfSetPart]

end ProductIdentity

end Papers.arxiv_2103_07831
