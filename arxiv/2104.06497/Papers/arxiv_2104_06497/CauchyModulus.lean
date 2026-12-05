module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The Cauchy Modulus of a Sequence in a Seminormed Group

This module formalizes the Cauchy modulus `ca((u_n)) = inf_n sup_{k, l ≥ n} ‖u_k - u_l‖`
from Section 4 of Chen, Kania, and Ruan, *Quantifying shrinking and boundedly complete bases*
(`arXiv:2104.06497v1`, lines 462–466), using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06497».cauchyModulus`,
  `Papers.«arxiv-2104.06497».cauchyModulus_def`:
  definition and unfolding of the Cauchy modulus `inf_n sup_{k, l ≥ n} ‖u k - u l‖`.
* `Papers.«arxiv-2104.06497».cauchyModulus_nonneg`,
  `Papers.«arxiv-2104.06497».cauchyModulus_le_of_forall_sub_le`,
  `Papers.«arxiv-2104.06497».le_cauchyModulus_of_forall`:
  nonnegativity and universal upper/lower bound criteria.
* `Papers.«arxiv-2104.06497».cauchyModulus_smul`:
  positive homogeneity under scalar multiplication on bounded sequences.
* `Papers.«arxiv-2104.06497».cauchyModulus_eq_zero_iff`:
  vanishing characterization `cauchyModulus u = 0 ↔ CauchySeq u` for bounded sequences.
* `Papers.«arxiv-2104.06497».exists_strictMono_norm_sum_Ico_gt_of_lt_cauchyModulus`:
  extraction of disjoint contiguous blocks with norm strictly above a threshold below
  `cauchyModulus` of partial sums.

## Source correspondence

* `arXiv:2104.06497v1`, Section 4 (`\label{sect:boundedly}`), lines 462–466:
  `cauchyModulus`, `cauchyModulus_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

section CauchyModulus

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The Cauchy modulus `ca((u_n)) = inf_n sup_{k, l ≥ n} ‖u_k - u_l‖` of a sequence
`u : ℕ → X`, measuring how far `u` is from being norm-Cauchy. -/
def cauchyModulus (u : ℕ → X) : ℝ :=
  sInf (Set.range fun n : ℕ ↦ sSup { r : ℝ | ∃ k ≥ n, ∃ l ≥ n, r = ‖u k - u l‖ })

/-- Definitional unfolding of `cauchyModulus`. -/
theorem cauchyModulus_def (u : ℕ → X) :
    cauchyModulus u =
      sInf (Set.range fun n : ℕ ↦ sSup { r : ℝ | ∃ k ≥ n, ∃ l ≥ n, r = ‖u k - u l‖ }) :=
  (rfl)

private def cauchyTailSet (u : ℕ → X) (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ k ≥ n, ∃ l ≥ n, r = ‖u k - u l‖ }

private lemma zero_mem_cauchyTailSet (u : ℕ → X) (n : ℕ) : (0 : ℝ) ∈ cauchyTailSet u n :=
  ⟨n, le_rfl, n, le_rfl, by simp⟩

private lemma bddAbove_cauchyTailSet {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u))
    (n : ℕ) : BddAbove (cauchyTailSet u n) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨M + M, fun r ⟨k, _, l, _, hr⟩ ↦ ?_⟩
  rw [hr]
  exact (norm_sub_le (u k) (u l)).trans
    (add_le_add (hM (u k) ⟨k, rfl⟩) (hM (u l) ⟨l, rfl⟩))

private lemma sSup_cauchyTailSet_nonneg (u : ℕ → X) (n : ℕ) :
    0 ≤ sSup (cauchyTailSet u n) := by
  by_cases h : BddAbove (cauchyTailSet u n)
  · exact le_csSup h (zero_mem_cauchyTailSet u n)
  · exact (Real.sSup_of_not_bddAbove h).ge

private lemma bddBelow_range_sSup_cauchyTailSet (u : ℕ → X) :
    BddBelow (Set.range fun n : ℕ ↦ sSup (cauchyTailSet u n)) :=
  ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ sSup_cauchyTailSet_nonneg u n⟩

/-- Nonnegativity of `cauchyModulus`. -/
theorem cauchyModulus_nonneg (u : ℕ → X) : 0 ≤ cauchyModulus u :=
  Real.sInf_nonneg fun _ ⟨n, hn⟩ ↦ hn ▸ sSup_cauchyTailSet_nonneg u n

/-- If all pairwise differences `‖u k - u l‖` are bounded above by `C`, then
`cauchyModulus u ≤ C`. -/
theorem cauchyModulus_le_of_forall_sub_le {u : ℕ → X} {C : ℝ}
    (h : ∀ k l, ‖u k - u l‖ ≤ C) : cauchyModulus u ≤ C := by
  refine (csInf_le (bddBelow_range_sSup_cauchyTailSet u) ⟨0, rfl⟩).trans ?_
  refine csSup_le ⟨0, zero_mem_cauchyTailSet u 0⟩ ?_
  rintro _ ⟨k, _, l, _, rfl⟩
  exact h k l

/-- If for every `n` there exist `k, l ≥ n` with `C ≤ ‖u k - u l‖`, then
`C ≤ cauchyModulus u` whenever `u` is bounded. -/
theorem le_cauchyModulus_of_forall {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u))
    {C : ℝ} (h : ∀ n, ∃ k ≥ n, ∃ l ≥ n, C ≤ ‖u k - u l‖) : C ≤ cauchyModulus u := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk, l, hl, hC⟩ := h n
  exact hC.trans (le_csSup (bddAbove_cauchyTailSet hbdd n) ⟨k, hk, l, hl, rfl⟩)

/-- Positive homogeneity of `cauchyModulus` under scalar multiplication on bounded sequences. -/
theorem cauchyModulus_smul [NormedSpace ℝ X] (c : ℝ) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    cauchyModulus (fun n ↦ c • u n) = |c| * cauchyModulus u := by
  have hbdd_c : Bornology.IsBounded (Set.range fun n ↦ c • u n) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine isBounded_iff_forall_norm_le.mpr ⟨|c| * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM (u n) ⟨n, rfl⟩) (abs_nonneg c)
  have htail (n : ℕ) :
      sSup (cauchyTailSet (fun m ↦ c • u m) n) = |c| * sSup (cauchyTailSet u n) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, zero_mem_cauchyTailSet _ n⟩ ?_
      rintro _ ⟨k, hk, l, hl, rfl⟩
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_cauchyTailSet hbdd n) ⟨k, hk, l, hl, rfl⟩) (abs_nonneg c)
    · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
      · rw [← hc0, zero_mul]
        exact sSup_cauchyTailSet_nonneg _ n
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le ⟨0, zero_mem_cauchyTailSet u n⟩ ?_
        rintro _ ⟨k, hk, l, hl, rfl⟩
        rw [le_div_iff₀' hc_pos, ← Real.norm_eq_abs, ← norm_smul, smul_sub]
        exact le_csSup (bddAbove_cauchyTailSet hbdd_c n) ⟨k, hk, l, hl, rfl⟩
  rw [cauchyModulus_def, cauchyModulus_def]
  change sInf (Set.range fun n ↦ sSup (cauchyTailSet (fun m ↦ c • u m) n)) =
    |c| * sInf (Set.range fun n ↦ sSup (cauchyTailSet u n))
  simp_rw [htail]
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
    · rw [← hc0, zero_mul]
      simp_rw [zero_mul]
      simp
    · rw [← div_le_iff₀' hc_pos]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      rw [div_le_iff₀' hc_pos]
      exact csInf_le
        ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ mul_nonneg (abs_nonneg c) (sSup_cauchyTailSet_nonneg u m)⟩
        ⟨n, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact mul_le_mul_of_nonneg_left
      (csInf_le (bddBelow_range_sSup_cauchyTailSet u) ⟨n, rfl⟩) (abs_nonneg c)

/-- A bounded sequence `u : ℕ → X` is norm-Cauchy if and only if `cauchyModulus u = 0`. -/
theorem cauchyModulus_eq_zero_iff {u : ℕ → X} (hbdd : Bornology.IsBounded (Set.range u)) :
    cauchyModulus u = 0 ↔ CauchySeq u := by
  constructor
  · intro h0
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlt : cauchyModulus u < ε := h0 ▸ hε
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      (csInf_lt_iff (bddBelow_range_sSup_cauchyTailSet u) (Set.range_nonempty _)).mp hlt
    refine ⟨n, fun k hk l hl ↦ ?_⟩
    rw [dist_eq_norm]
    exact (le_csSup (bddAbove_cauchyTailSet hbdd n) ⟨k, hk, l, hl, rfl⟩).trans_lt hn
  · intro hcauchy
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (cauchyModulus_nonneg u)
    rw [zero_add]
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 2) (half_pos hε)
    have hsup : sSup (cauchyTailSet u n) ≤ ε / 2 := by
      refine csSup_le ⟨0, zero_mem_cauchyTailSet u n⟩ ?_
      rintro _ ⟨k, hk, l, hl, rfl⟩
      exact (dist_eq_norm (u k) (u l) ▸ hn k hk l hl).le
    exact (csInf_le (bddBelow_range_sSup_cauchyTailSet u) ⟨n, rfl⟩).trans
      (hsup.trans (half_lt_self hε).le)

/-- From a series `v : ℕ → X` with bounded partial sums and
`0 < c < cauchyModulus (∑_{i < n} v i)`, extract a strictly increasing index sequence
`k : ℕ → ℕ` whose disjoint contiguous blocks
`∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), v i` all have norm strictly exceeding `c`. -/
theorem exists_strictMono_norm_sum_Ico_gt_of_lt_cauchyModulus {v : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, v i))
    {c : ℝ} (hc0 : 0 < c)
    (hlt : c < cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, v i)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ n, c < ‖∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), v i‖ := by
  let u : ℕ → X := fun n ↦ ∑ i ∈ Finset.range n, v i
  have hstep (N : ℕ) : ∃ p ≥ N, ∃ q > p, c < ‖∑ i ∈ Finset.Ico p q, v i‖ := by
    have hlt_N : c < sSup (cauchyTailSet u N) :=
      hlt.trans_le (csInf_le (bddBelow_range_sSup_cauchyTailSet u) ⟨N, rfl⟩)
    obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, hpq⟩ :=
      (lt_csSup_iff (bddAbove_cauchyTailSet hbdd N) ⟨0, zero_mem_cauchyTailSet u N⟩).mp hlt_N
    rcases lt_trichotomy p q with hlt_pq | rfl | hgt_qp
    · refine ⟨p, hp, q, hlt_pq, ?_⟩
      have hdiff : ∑ i ∈ Finset.Ico p q, v i = u q - u p := by
        apply eq_sub_of_add_eq'
        exact Finset.sum_range_add_sum_Ico v hlt_pq.le
      rwa [hdiff, norm_sub_rev]
    · rw [sub_self, norm_zero] at hpq
      exact absurd hc0 (not_lt.mpr hpq.le)
    · refine ⟨q, hq, p, hgt_qp, ?_⟩
      have hdiff : ∑ i ∈ Finset.Ico q p, v i = u p - u q := by
        apply eq_sub_of_add_eq'
        exact Finset.sum_range_add_sum_Ico v hgt_qp.le
      rwa [hdiff]
  choose fp hfp fq hfq hblock using hstep
  let pq : ℕ → ℕ × ℕ := fun n ↦
    Nat.rec (fp 0, fq 0) (fun _ prev ↦ (fp (prev.2 + 1), fq (prev.2 + 1))) n
  have hpq_lt (n : ℕ) : (pq n).1 < (pq n).2 := by
    cases n with
    | zero => exact hfq 0
    | succ m => exact hfq ((pq m).2 + 1)
  have hpq_step (n : ℕ) : (pq n).2 < (pq (n + 1)).1 :=
    (Nat.lt_succ_self (pq n).2).trans_le (hfp ((pq n).2 + 1))
  have hpq_block (n : ℕ) : c < ‖∑ i ∈ Finset.Ico (pq n).1 (pq n).2, v i‖ := by
    cases n with
    | zero => exact hblock 0
    | succ m => exact hblock ((pq m).2 + 1)
  let k : ℕ → ℕ := fun m ↦ if m % 2 = 0 then (pq (m / 2)).1 else (pq (m / 2)).2
  have hk_even (n : ℕ) : k (2 * n) = (pq n).1 := by
    simp [k, Nat.mul_mod_right, Nat.mul_div_right _ zero_lt_two]
  have hk_odd (n : ℕ) : k (2 * n + 1) = (pq n).2 := by
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [k, hmod, hdiv]
  refine ⟨k, strictMono_nat_of_lt_succ fun m ↦ ?_, fun n ↦ ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
      rw [hk_even, hk_odd]
      exact hpq_lt n
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
      rw [hk_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, hk_even]
      exact hpq_step n
  · rw [hk_even, hk_odd]
    exact hpq_block n

end CauchyModulus

end

end Papers.arxiv_2104_06497
