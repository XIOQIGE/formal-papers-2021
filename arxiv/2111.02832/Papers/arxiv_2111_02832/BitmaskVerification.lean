module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automating John P. D'Angelo's method to study Complete Polynomial Sequences",
   arXiv:2111.02832, https://arxiv.org/abs/2111.02832. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02832.InductiveCutoff

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Bitmask Dynamic-Programming Certificate for Generating-Function Verification (`arXiv:2111.02832`)

Formalizes the finite generating-function coefficient verification step (Step 1 and the base-case
interval check `N₀ < y ≤ p(N₁)`) from Shalosh B. Ekhad and Doron Zeilberger, *Automating John
P. D'Angelo's method to study Complete Polynomial Sequences*
(`main.tex`, `arXiv:2111.02832`):

- `Papers.arxiv_2111_02832.prefixReachMask`: computable arbitrary-precision `Nat` bitmask
  tracking the support of `∏_{k=0}^{M-1} (1 + q^{a_k})`.
- `Papers.arxiv_2111_02832.testBit_prefixReachMask_iff`: exact equivalence between bit `n` of
  `prefixReachMask a M` and `n ∈ Nat.prefixSubsetSums a M`.
- `Papers.arxiv_2111_02832.intervalMask` and
  `Papers.arxiv_2111_02832.forall_prefixSubsetSums_of_bitmask`: single-mask bitwise certificate
  verifying that every integer in `(N₀, B]` is a prefix subset sum.
- `Papers.arxiv_2111_02832.largestExceptionalValue_one_eq_of_cert`: combines the bitmask
  certificate with `dangelo_cutoff_induction` to establish `λ_{j₀, 1}(p) = N₀`.

## Main declarations

- `Papers.arxiv_2111_02832.prefixReachMask`
- `Papers.arxiv_2111_02832.testBit_prefixReachMask_iff`
- `Papers.arxiv_2111_02832.intervalMask`
- `Papers.arxiv_2111_02832.testBit_intervalMask_iff`
- `Papers.arxiv_2111_02832.forall_prefixSubsetSums_of_bitmask`
- `Papers.arxiv_2111_02832.largestExceptionalValue_one_eq_of_cert`

## Source correspondence

- `main.tex` (Step 1 and base-case verification `N₀` to `p(N₁)`):
  - Support of `∏_{j=j₀}^{j₀+M-1} (1 + q^{p(j)})`: `prefixReachMask`,
    `testBit_prefixReachMask_iff`.
  - Verification of non-representability of `N₀` and representability of `(N₀, p(N₁)]`:
    `intervalMask`, `forall_prefixSubsetSums_of_bitmask`,
    `largestExceptionalValue_one_eq_of_cert`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02832

open Polynomial PaperLib PaperLib.Polynomial

/-! ### 1. Computable Subset-Sum Reachability Bitmask -/

/-- Computable `Nat` bitmask whose `n`-th bit is `true` if and only if `n` is a subset sum of
`a 0, a 1, ..., a (M - 1)` (the support of `∏_{k < M} (1 + q^{a_k})`). -/
def prefixReachMask (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | M + 1 =>
    let prev := prefixReachMask a M
    prev ||| (prev <<< a M)

/-- Bit `n` of `prefixReachMask a M` is `true` if and only if `n ∈ Nat.prefixSubsetSums a M`. -/
theorem testBit_prefixReachMask_iff (a : ℕ → ℕ) (M n : ℕ) :
    (prefixReachMask a M).testBit n = true ↔ n ∈ Nat.prefixSubsetSums a M := by
  induction M generalizing n with
  | zero =>
    rcases n with _ | n
    · have hbit : (prefixReachMask a 0).testBit 0 = true := by simp [prefixReachMask]
      rw [hbit]
      exact ⟨fun _ ↦ Nat.zero_mem_prefixSubsetSums a 0, fun _ ↦ rfl⟩
    · have hbit : (prefixReachMask a 0).testBit (n + 1) = false := by
        rw [prefixReachMask, Nat.testBit_succ]; simp
      rw [hbit]
      refine ⟨fun h ↦ False.elim (Bool.false_ne_true h), ?_⟩
      rintro ⟨F, hF_sub, hF_sum⟩
      rw [Finset.range_zero, Finset.subset_empty] at hF_sub
      subst hF_sub
      simp at hF_sum
  | succ M ih =>
    simp only [prefixReachMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, ih]
    constructor
    · rintro (h | ⟨hle, hsub⟩)
      · exact Nat.prefixSubsetSums_mono (Nat.le_succ M) h
      · obtain ⟨F, hF_sub, hF_sum⟩ := Nat.mem_prefixSubsetSums_iff.mp hsub
        have hM_notMem : M ∉ F := fun hm ↦ lt_irrefl M (Finset.mem_range.mp (hF_sub hm))
        refine Nat.mem_prefixSubsetSums_iff.mpr ⟨insert M F, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with heq | hiF
          · rw [heq]; exact Finset.mem_range.mpr (Nat.lt_succ_self M)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hF_sub hiF)))
        · rw [Finset.sum_insert hM_notMem, hF_sum, Nat.add_sub_of_le hle]
    · intro h
      obtain ⟨F, hF_sub, hF_sum⟩ := Nat.mem_prefixSubsetSums_iff.mp h
      by_cases hM : M ∈ F
      · right
        have hle : a M ≤ n := hF_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hM
        refine ⟨hle, Nat.mem_prefixSubsetSums_iff.mpr ⟨F.erase M, fun i hi ↦ ?_, ?_⟩⟩
        · obtain ⟨_, hiF⟩ := Finset.mem_erase.mp hi
          have hlt := Finset.mem_range.mp (hF_sub hiF)
          exact Finset.mem_range.mpr (by omega)
        · have hadd := Finset.add_sum_erase F a hM
          omega
      · left
        refine Nat.mem_prefixSubsetSums_iff.mpr ⟨F, fun i hi ↦ ?_, hF_sum⟩
        have hne : i ≠ M := fun heq ↦ hM (heq ▸ hi)
        have hlt := Finset.mem_range.mp (hF_sub hi)
        exact Finset.mem_range.mpr (by omega)

/-- Bitmask with `1` bits precisely in positions `[lo, hi]`. -/
def intervalMask (lo hi : ℕ) : ℕ :=
  ((1 <<< (hi + 1 - lo)) - 1) <<< lo

/-- Bit `n` of `intervalMask lo hi` is `true` if and only if `lo ≤ n ∧ n ≤ hi`. -/
theorem testBit_intervalMask_iff (lo hi n : ℕ) :
    (intervalMask lo hi).testBit n = true ↔ lo ≤ n ∧ n ≤ hi := by
  simp only [intervalMask, Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  omega

/-- Single bitwise certificate verifying that every integer `y` with `N₀ < y ≤ B` belongs to
`Nat.prefixSubsetSums a M`. -/
theorem forall_prefixSubsetSums_of_bitmask {a : ℕ → ℕ} {M N₀ B : ℕ}
    (hcert : (prefixReachMask a M &&& intervalMask (N₀ + 1) B) = intervalMask (N₀ + 1) B) :
    ∀ y : ℕ, N₀ < y → y ≤ B → y ∈ Nat.prefixSubsetSums a M := by
  intro y hy_lo hy_hi
  rw [← testBit_prefixReachMask_iff]
  have hbit := congrArg (fun m : ℕ ↦ m.testBit y) hcert
  rw [Nat.testBit_and] at hbit
  have hmask : (intervalMask (N₀ + 1) B).testBit y = true :=
    (testBit_intervalMask_iff (N₀ + 1) B y).mpr ⟨by omega, hy_hi⟩
  rw [hmask, Bool.and_true] at hbit
  exact hbit

/-! ### 2. Combining Bitmask Certificates with D'Angelo's Cutoff Induction -/

private lemma prefixReachMask_congr {a b : ℕ → ℕ} (M : ℕ) (h : ∀ k < M, a k = b k) :
    prefixReachMask a M = prefixReachMask b M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [prefixReachMask]
    rw [ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h M (Nat.lt_succ_self M)]

private lemma isRepresentableAtLeast_one_of_mem_prefixSubsetSums {f : intValued ℤ ℚ} {j₀ M y : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ)))
    (hy : y ∈ Nat.prefixSubsetSums (polyNatSeq f j₀) M) :
    IsRepresentableAtLeast f j₀ 1 y := by
  have hpos_seq : ∀ k : ℕ, 0 < polyNatSeq f j₀ k := fun k ↦ by
    rw [polyNatSeq_apply, ← Nat.cast_add]
    exact Int.pos_iff_toNat_pos.mp (hpos (j₀ + k) (Nat.le_add_right j₀ k))
  have hinj : Function.Injective (polyNatSeq f j₀) := by
    intro i₁ i₂ heq
    have h1 : 0 ≤ evalInt f ((j₀ + i₁ : ℕ) : ℤ) :=
      (hpos (j₀ + i₁) (Nat.le_add_right j₀ i₁)).le
    have h2 : 0 ≤ evalInt f ((j₀ + i₂ : ℕ) : ℤ) :=
      (hpos (j₀ + i₂) (Nat.le_add_right j₀ i₂)).le
    have hcast : ((polyNatSeq f j₀ i₁ : ℕ) : ℤ) = ((polyNatSeq f j₀ i₂ : ℕ) : ℤ) :=
      congrArg Nat.cast heq
    simp only [polyNatSeq_apply, ← Nat.cast_add, Int.toNat_of_nonneg h1,
      Int.toNat_of_nonneg h2] at hcast
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
        (by omega : ((j₀ + i₁ : ℕ) : ℤ) < ((j₀ + i₂ : ℕ) : ℤ))).ne hcast
    · exact (hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
        (by omega : ((j₀ + i₂ : ℕ) : ℤ) < ((j₀ + i₁ : ℕ) : ℤ))).ne hcast.symm
  have hfin : Finite (Nat.distinctValueSumSet (polyNatSeq f j₀) y) :=
    (Nat.finite_distinctValueSumSet_of_pos hpos_seq y).to_subtype
  rw [isRepresentableAtLeast_iff, distinctWaysFrom_def, Nat.distinctValueSumCount_def,
    Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff, nonempty_subtype]
  have hsub : y ∈ Nat.distinctValueSums (polyNatSeq f j₀) := by
    rw [Nat.distinctValueSums_eq_subsetSums hinj]
    exact Nat.prefixSubsetSums_subset_subsetSums (polyNatSeq f j₀) M hy
  exact ⟨hsub, hfin⟩

private lemma not_isRepresentableAtLeast_one_of_bitmask_false {f : intValued ℤ ℚ} {j₀ M N₀ : ℕ}
    (hnonneg : ∀ j : ℕ, j₀ ≤ j → 0 ≤ evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ)))
    (hgt : ∀ k : ℕ, M ≤ k → N₀ < polyNatSeq f j₀ k)
    (hbit : (prefixReachMask (polyNatSeq f j₀) M).testBit N₀ = false) :
    ¬ IsRepresentableAtLeast f j₀ 1 N₀ := by
  rw [isRepresentableAtLeast_iff, distinctWaysFrom_eq_subsetSumCount hnonneg hmono N₀,
    Nat.subsetSumCount_eq_card_prefixSubsetSumFinset hgt, not_le, Nat.lt_one_iff,
    Finset.card_eq_zero]
  ext F
  simp only [Nat.mem_prefixSubsetSumFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hF_sub hF_sum
  have hmem : N₀ ∈ Nat.prefixSubsetSums (polyNatSeq f j₀) M :=
    Nat.mem_prefixSubsetSums_iff.mpr ⟨F, hF_sub, hF_sum⟩
  rw [← testBit_prefixReachMask_iff, hbit] at hmem
  exact Bool.false_ne_true hmem

/-- Master verification theorem for `C = 1`: combines D'Angelo's cutoff conditions with a
computable bitmask certificate on `seq` (agreeing pointwise with `polyNatSeq f j₀`) to prove
`largestExceptionalValue f j₀ 1 = N₀`. -/
theorem largestExceptionalValue_one_eq_of_cert {f : intValued ℤ ℚ} {j₀ N₀ N₁ M B : ℕ}
    {seq : ℕ → ℕ} (hseq : ∀ k : ℕ, polyNatSeq f j₀ k = seq k)
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (j₀ : ℤ)))
    (hN₁ : j₀ + 3 ≤ N₁)
    (hcutoff₁ : ∀ N : ℕ, N₁ ≤ N → (N₀ : ℤ) ≤ evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ))
    (hcutoff₂ : ∀ N : ℕ, N₁ ≤ N → 0 < 2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ))
    (hB : (evalInt f (N₁ : ℤ)).toNat ≤ B)
    (hgt : ∀ k : ℕ, M ≤ k → N₀ < seq k)
    (hN₀_cert : (prefixReachMask seq M).testBit N₀ = false)
    (hbase_cert : (prefixReachMask seq M &&& intervalMask (N₀ + 1) B) = intervalMask (N₀ + 1) B) :
    largestExceptionalValue f j₀ 1 = N₀ := by
  have hmask_eq : prefixReachMask (polyNatSeq f j₀) M = prefixReachMask seq M :=
    prefixReachMask_congr M fun k _ ↦ hseq k
  have hN₀ : ¬ IsRepresentableAtLeast f j₀ 1 N₀ :=
    not_isRepresentableAtLeast_one_of_bitmask_false (fun j hj ↦ (hpos j hj).le) hmono
      (fun k hk ↦ by rw [hseq k]; exact hgt k hk) (hmask_eq ▸ hN₀_cert)
  have hbase_seq := forall_prefixSubsetSums_of_bitmask hbase_cert
  have hbase : ∀ y : ℕ, N₀ < y → y ≤ (evalInt f (N₁ : ℤ)).toNat →
      IsRepresentableAtLeast f j₀ 1 y := by
    intro y hy_lo hy_hi
    have hy_mem : y ∈ Nat.prefixSubsetSums (polyNatSeq f j₀) M := by
      have hm := hbase_seq y hy_lo (hy_hi.trans hB)
      obtain ⟨F, hF_sub, hF_sum⟩ := Nat.mem_prefixSubsetSums_iff.mp hm
      exact Nat.mem_prefixSubsetSums_iff.mpr ⟨F, hF_sub, by simp_rw [hseq]; exact hF_sum⟩
    exact isRepresentableAtLeast_one_of_mem_prefixSubsetSums hpos hmono hy_mem
  have hmono₁ : StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ)) :=
    hmono.mono (Set.Ici_subset_Ici.mpr (by exact_mod_cast (show j₀ ≤ N₁ by omega)))
  exact largestExceptionalValue_eq_of_dangelo_cutoff hpos hmono₁ hN₁ hcutoff₁ hcutoff₂ hN₀ hbase

end Papers.arxiv_2111_02832
