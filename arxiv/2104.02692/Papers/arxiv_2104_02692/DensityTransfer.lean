module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02692.Defs

import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Set Coprimality, Density Subsequences, and Partition Log-Ratio Transfer

This module provides the arithmetic coprimality, asymptotic density subsequence, and partition
log-ratio transfer infrastructure for *Exact Limit Theorems for Restricted Integer Partitions*
(`arXiv:2104.02692v1`) by Asaf Cohen and Asaf Shapira.

## Main declarations

- **Set coprimality and finite coprime patch extraction**:
  `Papers.arxiv_2104_02692.setGcd_diff_zero`,
  `Papers.arxiv_2104_02692.setGcd_eq_one_of_one_mem`,
  `Papers.arxiv_2104_02692.setGcd_eq_one_of_mem_and_succ_mem`,
  `Papers.arxiv_2104_02692.exists_finset_subset_diff_zero_gcd_eq_one`,
  `Papers.arxiv_2104_02692.setGcd_lowerExtremalSet`,
  `Papers.arxiv_2104_02692.setGcd_upperExtremalSet`.
- **Asymptotic density bridges and lower-density attaining subsequence**:
  `Papers.arxiv_2104_02692.lowerAsymptoticDensity_diff_zero`,
  `Papers.arxiv_2104_02692.upperNaturalDensity_diff_zero`,
  `Papers.arxiv_2104_02692.lowerAsymptoticDensity_eq_liminf_prefixCardIcc`,
  `Papers.arxiv_2104_02692.exists_strictMono_pos_tendsto_lowerAsymptoticDensity_Icc`.
- **Partition log-ratio boundedness guards and asymptotic transfer**:
  `Papers.arxiv_2104_02692.tendsto_log_card_partition_div_sqrt`,
  `Papers.arxiv_2104_02692.tendsto_log_card_partition_floor_mul_div`,
  `Papers.arxiv_2104_02692.tendsto_two_mul_sqrt_div_log_card_partition_floor`,
  `Papers.arxiv_2104_02692.isBoundedUnder_le_div_log_card_partition_floor`,
  `Papers.arxiv_2104_02692.isCoboundedUnder_le_div_log_card_partition_floor`,
  `Papers.arxiv_2104_02692.isBoundedUnder_ge_div_log_card_partition_floor`,
  `Papers.arxiv_2104_02692.isCoboundedUnder_ge_div_log_card_partition_floor`,
  `Papers.arxiv_2104_02692.limsup_div_log_card_partition_floor_le`,
  `Papers.arxiv_2104_02692.le_limsup_div_log_card_partition_floor_of_subseq`,
  `Papers.arxiv_2104_02692.le_liminf_div_log_card_partition_floor`,
  `Papers.arxiv_2104_02692.liminf_div_log_card_partition_floor_le_of_subseq`.

## Source correspondence

- `main.tex`:
  - ``: Frobenius coprime patch extraction and `limsup`/`liminf` transfer
    along $\log p(\lfloor c n \rfloor)$.
  - ``: `setGcd_lowerExtremalSet` and lower-density subsequence attainment.
  - ``: `setGcd_upperExtremalSet` and upper-limit subsequence transfer.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition
open Filter ProbabilityTheory Dynamics
open scoped Topology

/-! ### 1. Set Coprimality and Finite Coprime Patch Extraction -/

section SetCoprimality

/-- Removing $0$ from a subset $A \subseteq \mathbb{N}$ leaves `Nat.setGcd A` unchanged. -/
theorem setGcd_diff_zero (A : Set ℕ) : Nat.setGcd (A \ {0}) = Nat.setGcd A := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_setGcd_iff.mpr fun x hx ↦
      (eq_or_ne x 0).elim (fun h ↦ by subst h; exact dvd_zero _)
        fun h ↦ Nat.setGcd_dvd_of_mem ⟨hx, h⟩
  · exact Nat.setGcd_mono Set.sdiff_subset

/-- If $1 \in A$, then `Nat.setGcd A = 1`. -/
theorem setGcd_eq_one_of_one_mem {A : Set ℕ} (h1 : 1 ∈ A) : Nat.setGcd A = 1 :=
  Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem h1)

/-- If $a \in A$ and $a + 1 \in A$, then `Nat.setGcd A = 1`. -/
theorem setGcd_eq_one_of_mem_and_succ_mem {A : Set ℕ} {a : ℕ}
    (ha : a ∈ A) (ha1 : a + 1 ∈ A) : Nat.setGcd A = 1 :=
  Nat.dvd_one.mp
    ((Nat.dvd_add_right (Nat.setGcd_dvd_of_mem ha)).mp (Nat.setGcd_dvd_of_mem ha1))

private lemma exists_finset_subset_diff_zero_gcd_eq_one_aux {A : Set ℕ} (hA : Nat.setGcd A = 1) :
    ∀ d : ℕ, 0 < d → ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A \ {0} →
      Nat.setGcd (F : Set ℕ) = d →
      ∃ G : Finset ℕ, (G : Set ℕ) ⊆ A \ {0} ∧ G.gcd id = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_pos F hFA hd_eq
    rcases eq_or_ne d 1 with rfl | hd_ne1
    · exact ⟨F, hFA, (Nat.setGcd_coe_finset F).symm.trans hd_eq⟩
    · have hnot_dvd_all : ¬ (∀ x ∈ A \ {0}, d ∣ x) := by
        intro hdvd
        have hd_dvd_gcd : d ∣ Nat.setGcd (A \ {0}) := Nat.dvd_setGcd_iff.mpr hdvd
        rw [setGcd_diff_zero, hA, Nat.dvd_one] at hd_dvd_gcd
        exact hd_ne1 hd_dvd_gcd
      push Not at hnot_dvd_all
      obtain ⟨x, hxA, hndvd⟩ := hnot_dvd_all
      have hdnt : DvdNotUnit (Nat.setGcd ((insert x F : Finset ℕ) : Set ℕ)) d := by
        rw [Finset.coe_insert, ← hd_eq]
        exact Nat.dvdNotUnit_setGcd_insert (hd_eq ▸ hndvd)
      rcases hdnt with ⟨hne0, k, hk_nu, hk⟩
      have hpos' : 0 < Nat.setGcd ((insert x F : Finset ℕ) : Set ℕ) := Nat.pos_of_ne_zero hne0
      have hk_gt1 : 1 < k := by
        rcases k with _ | _ | k
        · simp only [mul_zero] at hk; exact absurd hk hd_pos.ne'
        · exact absurd isUnit_one hk_nu
        · omega
      have hlt' : Nat.setGcd ((insert x F : Finset ℕ) : Set ℕ) < d := by
        calc Nat.setGcd ((insert x F : Finset ℕ) : Set ℕ)
            = Nat.setGcd ((insert x F : Finset ℕ) : Set ℕ) * 1 := (mul_one _).symm
          _ < Nat.setGcd ((insert x F : Finset ℕ) : Set ℕ) * k :=
              Nat.mul_lt_mul_of_pos_left hk_gt1 hpos'
          _ = d := hk.symm
      have hsub' : ((insert x F : Finset ℕ) : Set ℕ) ⊆ A \ {0} := by
        rw [Finset.coe_insert]
        exact Set.insert_subset hxA hFA
      exact ih _ hlt' hpos' (insert x F) hsub' rfl

/-- If `Nat.setGcd A = 1`, then $A \setminus \{0\}$ contains a finite subset $F$ with
`F.gcd id = 1`. -/
theorem exists_finset_subset_diff_zero_gcd_eq_one {A : Set ℕ} (hA : Nat.setGcd A = 1) :
    ∃ F : Finset ℕ, (F : Set ℕ) ⊆ A \ {0} ∧ F.gcd id = 1 := by
  have hne0 : Nat.setGcd (A \ {0}) ≠ 0 := by rw [setGcd_diff_zero, hA]; exact one_ne_zero
  obtain ⟨a₀, ha₀, ha₀_ne0⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero hne0
  have hsub : (({a₀} : Finset ℕ) : Set ℕ) ⊆ A \ {0} := by
    rw [Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr ha₀
  have hpos : 0 < Nat.setGcd (({a₀} : Finset ℕ) : Set ℕ) := by
    rw [Nat.setGcd_coe_finset]
    simpa using Nat.pos_of_ne_zero ha₀_ne0
  exact exists_finset_subset_diff_zero_gcd_eq_one_aux hA _ hpos {a₀} hsub rfl

/-- When $0 < \alpha$ and $1 / \alpha < n_0$, `lowerExtremalSet α n₀` has `Nat.setGcd` equal to
$1$. -/
theorem setGcd_lowerExtremalSet {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α) (hn₀ : 1 / α < (n₀ : ℝ)) :
    Nat.setGcd (lowerExtremalSet α n₀) = 1 :=
  setGcd_eq_one_of_one_mem (one_mem_lowerExtremalSet hα0 hn₀)

private lemma two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- When $0 < \beta < 1$, `upperExtremalSet β` has `Nat.setGcd` equal to $1$. -/
theorem setGcd_upperExtremalSet {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Nat.setGcd (upperExtremalSet β) = 1 := by
  set f₀ : ℕ := upperExtremalScale β 0
  set f₁ : ℕ := upperExtremalScale β 1
  have hf₀_ge2 : 2 ≤ f₀ := two_le_upperExtremalScale_zero hβ0 hβ1
  have hf₁_eq : f₁ = 2 ^ f₀ := upperExtremalScale_succ β 0
  have hf₁_ge2 : 2 ≤ f₁ := two_le_upperExtremalScale hβ0 hβ1 1
  have h2mul_le_f₁ : 2 * f₀ ≤ f₁ := hf₁_eq ▸ two_mul_le_two_pow hf₀_ge2
  have hinv_le : 1 / β ≤ (f₀ : ℝ) := by
    rw [show f₀ = ⌈1 / β⌉₊ from upperExtremalScale_zero β]
    exact Nat.le_ceil (1 / β)
  have h2div_le : 2 / β ≤ (f₁ : ℝ) := by
    calc 2 / β = 2 * (1 / β) := by ring
      _ ≤ 2 * (f₀ : ℝ) := by linarith
      _ = ((2 * f₀ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (f₁ : ℝ) := by exact_mod_cast h2mul_le_f₁
  have h2_le_mul : 2 ≤ β * (f₁ : ℝ) := by linarith [(div_le_iff₀ hβ0).mp h2div_le]
  have hceil_le : ⌈(1 - β) * (f₁ : ℝ) + 1⌉₊ ≤ f₁ - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub (by omega : 1 ≤ f₁), Nat.cast_one]
    linarith
  have hm1_mem_blk : f₁ - 1 ∈ upperExtremalBlock β 1 :=
    mem_upperExtremalBlock_iff.mpr ⟨hceil_le, Nat.sub_le f₁ 1⟩
  have hf₁_mem_blk : f₁ ∈ upperExtremalBlock β 1 :=
    mem_upperExtremalBlock_iff.mpr ⟨hceil_le.trans (Nat.sub_le f₁ 1), le_rfl⟩
  have hm1_mem : f₁ - 1 ∈ upperExtremalSet β := subset_upperExtremalSet β 1 hm1_mem_blk
  have hf₁_mem : (f₁ - 1) + 1 ∈ upperExtremalSet β := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ f₁)]
    exact subset_upperExtremalSet β 1 hf₁_mem_blk
  exact setGcd_eq_one_of_mem_and_succ_mem hm1_mem hf₁_mem

end SetCoprimality

/-! ### 2. Asymptotic Density Bridges and Lower-Density Attaining Subsequence -/

section DensityBridges

/-- Removing $0$ from $A \subseteq \mathbb{N}$ leaves `lowerAsymptoticDensity A` unchanged. -/
theorem lowerAsymptoticDensity_diff_zero (A : Set ℕ) :
    lowerAsymptoticDensity (A \ {0}) = lowerAsymptoticDensity A := by
  refine lowerAsymptoticDensity_congr_symmDiff
    ((Set.finite_singleton 0).subset fun x hx ↦ ?_)
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff] at hx
  tauto

/-- Removing $0$ from $A \subseteq \mathbb{N}$ leaves `upperNaturalDensity A` unchanged. -/
theorem upperNaturalDensity_diff_zero (A : Set ℕ) :
    upperNaturalDensity (A \ {0}) = upperNaturalDensity A :=
  upperNaturalDensity_diff_finite A (Set.finite_singleton 0)

/-- One-based closed-interval expression for lower asymptotic density:
$\underline{d}(A) = \liminf_{N \to \infty} |A \cap \{1, \dots, N\}| / N$. -/
theorem lowerAsymptoticDensity_eq_liminf_prefixCardIcc (A : Set ℕ) :
    lowerAsymptoticDensity A =
      Filter.liminf (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop := by
  calc lowerAsymptoticDensity A
      = lowerAsymptoticDensity (A \ {0}) := (lowerAsymptoticDensity_diff_zero A).symm
    _ = Filter.liminf (fun N : ℕ ↦ ((Set.Iic N ∩ (A \ {0})).ncard : ℝ) / (N : ℝ))
          Filter.atTop := lowerAsymptoticDensity_eq_liminf_Iic_div (A \ {0})
    _ = Filter.liminf (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop := by
          congr 1; funext N
          have hset : Set.Iic N ∩ (A \ {0}) = A ∩ Set.Icc 1 N := by
            ext k
            exact ⟨fun ⟨hkN, hkA, hk0⟩ ↦ ⟨hkA, Nat.pos_of_ne_zero hk0, hkN⟩,
              fun ⟨hkA, hk1, hkN⟩ ↦ ⟨hkN, hkA, Nat.pos_iff_ne_zero.mp hk1⟩⟩
          rw [prefixCardIcc_def, hset]

private lemma exists_strictMono_pos_tendsto_liminf {u : ℕ → ℝ}
    (hc : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u)
    (hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ u (seq k)) Filter.atTop
        (nhds (Filter.liminf u Filter.atTop)) := by
  let d : ℝ := Filter.liminf u Filter.atTop
  have hfreq : ∀ k : ℕ, ∃ᶠ N : ℕ in Filter.atTop,
      0 < N ∧ |u N - d| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hf1 : ∃ᶠ N : ℕ in Filter.atTop, u N < d + 1 / ((k : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt hc (lt_add_of_pos_right d hpos)
    have he1 : ∀ᶠ N : ℕ in Filter.atTop, d - 1 / ((k : ℝ) + 1) < u N :=
      Filter.eventually_lt_of_lt_liminf (sub_lt_self d hpos) hb
    have he2 : ∀ᶠ N : ℕ in Filter.atTop, 0 < N := Filter.eventually_gt_atTop 0
    exact (hf1.and_eventually (he1.and he2)).mono fun N ⟨h1, h2, h3⟩ ↦
      ⟨h3, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨seq, hmono, hspec⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨seq, hmono, fun k ↦ (hspec k).1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  refine hev.mono fun k hk ↦ ?_
  rw [Real.dist_eq]
  exact (hspec k).2.trans hk

/-- Every subset $A \subseteq \mathbb{N}$ admits a strictly increasing sequence $(N_k)_{k \in
\mathbb{N}}$ of positive integers along which $|A \cap \{1, \dots, N_k\}| / N_k \to
\underline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_lowerAsymptoticDensity_Icc (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (lowerAsymptoticDensity A)) := by
  rw [lowerAsymptoticDensity_eq_liminf_prefixCardIcc A]
  exact exists_strictMono_pos_tendsto_liminf
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop (prefixCardIcc_div_le_one A))
    (Filter.isBoundedUnder_of ⟨0, prefixCardIcc_div_nonneg A⟩)

end DensityBridges

/-! ### 3. Partition Log-Ratio Boundedness Guards and Asymptotic Transfer -/

section PartitionRatioTransfer

/-- Weak Hardy–Ramanujan asymptotic in ratio form: $\log p(n) / \sqrt{n} \to \pi \sqrt{2 / 3}$
as $n \to \infty$. -/
theorem tendsto_log_card_partition_div_sqrt :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Fintype.card (Nat.Partition n) : ℝ) / Real.sqrt n)
      Filter.atTop (nhds (Real.pi * Real.sqrt (2 / 3))) :=
  Nat.Partition.tendsto_log_card_partition_div_sqrt

/-- Weak Hardy–Ramanujan asymptotic along $n \mapsto \lfloor c n \rfloor_+$ for $c > 0$:
$\log p(\lfloor c n \rfloor_+) / (\pi \sqrt{2 c n / 3}) \to 1$ as $n \to \infty$. -/
theorem tendsto_log_card_partition_floor_mul_div {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) /
          (Real.pi * Real.sqrt (2 * c * (n : ℝ) / 3)))
      Filter.atTop (nhds 1) :=
  Nat.Partition.tendsto_log_card_partition_floor_mul_div hc

private lemma eventually_two_le_floor_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ ⌊c * (n : ℝ)⌋₊ :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually
    (Filter.eventually_ge_atTop (2 : ℝ))).mono fun _ hn ↦ Nat.le_floor hn

/-- Reciprocal Hardy–Ramanujan ratio along $n \mapsto \lfloor c n \rfloor_+$ ($c > 0$):
$2 \sqrt{c n} / \log p(\lfloor c n \rfloor_+) \to \sqrt{6} / \pi$ as $n \to \infty$. -/
theorem tendsto_two_mul_sqrt_div_log_card_partition_floor {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        2 * Real.sqrt (c * (n : ℝ)) /
          Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
      Filter.atTop (nhds (Real.sqrt 6 / Real.pi)) := by
  have hbase : Filter.Tendsto
      (fun n : ℕ ↦
        (Real.sqrt 6 / Real.pi) *
          (Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) /
            (Real.pi * Real.sqrt (2 * c * (n : ℝ) / 3)))⁻¹)
      Filter.atTop (nhds (Real.sqrt 6 / Real.pi)) := by
    simpa only [inv_one, mul_one] using
      (tendsto_log_card_partition_floor_mul_div hc).inv₀ one_ne_zero |>.const_mul
        (Real.sqrt 6 / Real.pi)
  refine hbase.congr' ?_
  filter_upwards [eventually_two_le_floor_mul hc, Filter.eventually_ge_atTop 1] with n hfl hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_ne : Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) ≠ 0 :=
    (log_card_partition_pos hfl).ne'
  have hsq1_ne : Real.sqrt (2 * c * (n : ℝ) / 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2_ne : Real.sqrt (c * (n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq_rel : Real.sqrt 6 * Real.sqrt (2 * c * (n : ℝ) / 3) =
      2 * Real.sqrt (c * (n : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) * (2 * c * (n : ℝ) / 3) = 4 * (c * (n : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [inv_div]
  field_simp [hlog_ne, hsq1_ne, hsq2_ne, hpi_ne]
  rw [hsq_rel]

private lemma tendsto_log_card_partition_div_log_card_partition_floor {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (Fintype.card (Nat.Partition n) : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
      Filter.atTop (nhds (1 / Real.sqrt c)) := by
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (Fintype.card (Nat.Partition n) : ℝ) / Real.sqrt n) *
          (2 * Real.sqrt (c * (n : ℝ)) /
            Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) /
          (2 * Real.sqrt c))
      Filter.atTop (nhds (1 / Real.sqrt c)) := by
    have hlim_eq :
        ((Real.pi * Real.sqrt (2 / 3)) * (Real.sqrt 6 / Real.pi)) / (2 * Real.sqrt c) =
          1 / Real.sqrt c := by
      have hsq : Real.sqrt (2 / 3) * Real.sqrt 6 = 2 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      calc ((Real.pi * Real.sqrt (2 / 3)) * (Real.sqrt 6 / Real.pi)) / (2 * Real.sqrt c)
          = (Real.sqrt (2 / 3) * Real.sqrt 6) / (2 * Real.sqrt c) := by
              field_simp [hpi_ne, hsc_ne]
        _ = 1 / Real.sqrt c := by rw [hsq]; field_simp [hsc_ne]
    rw [← hlim_eq]
    exact (tendsto_log_card_partition_div_sqrt.mul
      (tendsto_two_mul_sqrt_div_log_card_partition_floor hc)).div_const (2 * Real.sqrt c)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  rw [Real.sqrt_mul hc.le]
  field_simp [hsn_ne, hsc_ne]

private lemma eventually_div_log_card_partition_floor_le {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg_le : ∀ᶠ n : ℕ in Filter.atTop,
      g n ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) ≤
        1 / Real.sqrt c + 1 := by
  have hlt : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Fintype.card (Nat.Partition n) : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) <
      1 / Real.sqrt c + 1 :=
    (tendsto_log_card_partition_div_log_card_partition_floor hc).eventually
      (gt_mem_nhds (lt_add_one (1 / Real.sqrt c)))
  filter_upwards [hg_le, eventually_two_le_floor_mul hc, hlt] with n hgn hfl hn_lt
  have hlog_nn : 0 ≤ Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) :=
    (log_card_partition_pos hfl).le
  exact (div_le_div_of_nonneg_right hgn hlog_nn).trans hn_lt.le

private lemma eventually_div_log_card_partition_floor_nonneg {g : ℕ → ℝ} (c : ℝ)
    (hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) :=
  hg_nonneg.mono fun _ hn ↦
    div_nonneg hn (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Nat.Partition _)))

/-- Upper-boundedness guard for `Filter.limsup` of $g(n) / \log p(\lfloor c n \rfloor_+)$. -/
theorem isBoundedUnder_le_div_log_card_partition_floor {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg_le : ∀ᶠ n : ℕ in Filter.atTop,
      g n ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  Filter.isBoundedUnder_of_eventually_le (eventually_div_log_card_partition_floor_le hc hg_le)

/-- Coboundedness guard for `Filter.limsup` of $g(n) / \log p(\lfloor c n \rfloor_+)$. -/
theorem isCoboundedUnder_le_div_log_card_partition_floor {g : ℕ → ℝ} {c : ℝ} (_hc : 0 < c)
    (hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (eventually_div_log_card_partition_floor_nonneg c hg_nonneg)

/-- Lower-boundedness guard for `Filter.liminf` of $g(n) / \log p(\lfloor c n \rfloor_+)$. -/
theorem isBoundedUnder_ge_div_log_card_partition_floor {g : ℕ → ℝ} {c : ℝ} (_hc : 0 < c)
    (hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  Filter.isBoundedUnder_of_eventually_ge
    (eventually_div_log_card_partition_floor_nonneg c hg_nonneg)

/-- Coboundedness guard for `Filter.liminf` of $g(n) / \log p(\lfloor c n \rfloor_+)$. -/
theorem isCoboundedUnder_ge_div_log_card_partition_floor {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg_le : ∀ᶠ n : ℕ in Filter.atTop,
      g n ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ)) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop
    (eventually_div_log_card_partition_floor_le hc hg_le)

/-- Upper-limit transfer from $\sqrt{c n}$-scale upper bounds to $\log p(\lfloor c n \rfloor_+)$
denominators ($c > 0$). -/
theorem limsup_div_log_card_partition_floor_le {g r : ℕ → ℝ} {c K : ℝ} (hc : 0 < c)
    (hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n)
    (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hg_le : ∀ᶠ n : ℕ in Filter.atTop, g n ≤ (2 * K + r n) * Real.sqrt (c * (n : ℝ))) :
    Filter.limsup
        (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop ≤
      Real.sqrt 6 / Real.pi * K := by
  let u : ℕ → ℝ := fun n ↦
    (K + r n / 2) *
      (2 * Real.sqrt (c * (n : ℝ)) /
        Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (Real.sqrt 6 / Real.pi * K)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ K + r n / 2) Filter.atTop (nhds K) := by
      simpa only [zero_div, add_zero] using tendsto_const_nhds.add (hr.div_const 2)
    simpa only [mul_comm K] using
      h1.mul (tendsto_two_mul_sqrt_div_log_card_partition_floor hc)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) ≤ u n := by
    filter_upwards [hg_le, eventually_two_le_floor_mul hc] with n hgn hfl
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) :=
      (log_card_partition_pos hfl).le
    refine (div_le_div_of_nonneg_right hgn hlog_nn).trans_eq ?_
    dsimp only [u]
    ring
  calc Filter.limsup
        (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop
      ≤ Filter.limsup u Filter.atTop :=
        Filter.limsup_le_limsup hev
          (isCoboundedUnder_le_div_log_card_partition_floor hc hg_nonneg)
          hu_lim.isBoundedUnder_le
    _ = Real.sqrt 6 / Real.pi * K := hu_lim.limsup_eq

/-- Subsequence lower bound on `Filter.limsup` of $g(n) / \log p(\lfloor c n \rfloor_+)$ from a
$\sqrt{c n}$-scale lower bound along `seq` ($c > 0$). -/
theorem le_limsup_div_log_card_partition_floor_of_subseq
    {g L : ℕ → ℝ} {seq : ℕ → ℕ} {c L₀ : ℝ} (hc : 0 < c)
    (hg_le : ∀ᶠ n : ℕ in Filter.atTop,
      g n ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ))
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hL : Filter.Tendsto L Filter.atTop (nhds L₀))
    (hsub : ∀ᶠ i : ℕ in Filter.atTop,
      2 * L i * Real.sqrt (c * (seq i : ℝ)) ≤ g (seq i)) :
    Real.sqrt 6 / Real.pi * L₀ ≤
      Filter.limsup
        (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop := by
  let f : ℕ → ℝ := fun n ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)
  let v : ℕ → ℝ := fun i ↦
    L i * (2 * Real.sqrt (c * (seq i : ℝ)) /
      Real.log (Fintype.card (Nat.Partition ⌊c * (seq i : ℝ)⌋₊) : ℝ))
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds (Real.sqrt 6 / Real.pi * L₀)) := by
    simpa only [mul_comm L₀, Function.comp_def] using
      hL.mul ((tendsto_two_mul_sqrt_div_log_card_partition_floor hc).comp hseq)
  have hev : ∀ᶠ i : ℕ in Filter.atTop, v i ≤ f (seq i) := by
    filter_upwards [hsub, hseq.eventually (eventually_two_le_floor_mul hc)] with i hi hfl
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Nat.Partition ⌊c * (seq i : ℝ)⌋₊) : ℝ) :=
      (log_card_partition_pos hfl).le
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hlog_nn)
    dsimp only [v]
    ring
  have hf_cobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (f ∘ seq) :=
    Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop
      (hseq.eventually (eventually_div_log_card_partition_floor_le hc hg_le))
  have hf_bdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (f ∘ seq) := by
    obtain ⟨B, hB⟩ := hv_lim.isBoundedUnder_ge
    refine Filter.isBoundedUnder_of_eventually_ge (a := B) ?_
    filter_upwards [hB, hev] with i hBi hvi
    exact hBi.trans hvi
  have hf_cobdd_map : Filter.IsCoboundedUnder (· ≤ ·) (Filter.map seq Filter.atTop) f := by
    obtain ⟨B, hB⟩ := hv_lim.isBoundedUnder_ge
    refine Filter.isCoboundedUnder_le_of_eventually_le (Filter.map seq Filter.atTop) (x := B) ?_
    rw [Filter.eventually_map]
    filter_upwards [hB, hev] with i hBi hvi
    exact hBi.trans hvi
  calc Real.sqrt 6 / Real.pi * L₀
      = Filter.liminf v Filter.atTop := hv_lim.liminf_eq.symm
    _ ≤ Filter.liminf (f ∘ seq) Filter.atTop :=
        Filter.liminf_le_liminf hev hv_lim.isBoundedUnder_ge hf_cobdd_ge
    _ ≤ Filter.limsup (f ∘ seq) Filter.atTop :=
        Filter.liminf_le_limsup
          (hseq.isBoundedUnder_comp (isBoundedUnder_le_div_log_card_partition_floor hc hg_le))
          hf_bdd_ge
    _ ≤ Filter.limsup f Filter.atTop :=
        hseq.limsup_comp_le_limsup hf_cobdd_map
          (isBoundedUnder_le_div_log_card_partition_floor hc hg_le)

/-- Lower-limit transfer from $\sqrt{c n}$-scale lower bounds to $\log p(\lfloor c n \rfloor_+)$
denominators ($c > 0$). -/
theorem le_liminf_div_log_card_partition_floor {g r : ℕ → ℝ} {c K : ℝ} (hc : 0 < c)
    (hg_le : ∀ᶠ n : ℕ in Filter.atTop,
      g n ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ))
    (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hg_ge : ∀ᶠ n : ℕ in Filter.atTop, (2 * K - r n) * Real.sqrt (c * (n : ℝ)) ≤ g n) :
    Real.sqrt 6 / Real.pi * K ≤
      Filter.liminf
        (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop := by
  let u : ℕ → ℝ := fun n ↦
    (K - r n / 2) *
      (2 * Real.sqrt (c * (n : ℝ)) /
        Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (Real.sqrt 6 / Real.pi * K)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ K - r n / 2) Filter.atTop (nhds K) := by
      simpa only [zero_div, sub_zero] using tendsto_const_nhds.sub (hr.div_const 2)
    simpa only [mul_comm K] using
      h1.mul (tendsto_two_mul_sqrt_div_log_card_partition_floor hc)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      u n ≤ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) := by
    filter_upwards [hg_ge, eventually_two_le_floor_mul hc] with n hgn hfl
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ) :=
      (log_card_partition_pos hfl).le
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hgn hlog_nn)
    dsimp only [u]
    ring
  calc Real.sqrt 6 / Real.pi * K
      = Filter.liminf u Filter.atTop := hu_lim.liminf_eq.symm
    _ ≤ Filter.liminf
          (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
          Filter.atTop :=
        Filter.liminf_le_liminf hev hu_lim.isBoundedUnder_ge
          (isCoboundedUnder_ge_div_log_card_partition_floor hc hg_le)

/-- Subsequence upper bound on `Filter.liminf` of $g(n) / \log p(\lfloor c n \rfloor_+)$ from a
$\sqrt{c n}$-scale upper bound along `seq` ($c > 0$). -/
theorem liminf_div_log_card_partition_floor_le_of_subseq
    {g U : ℕ → ℝ} {seq : ℕ → ℕ} {c U₀ : ℝ} (hc : 0 < c)
    (hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n)
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hU : Filter.Tendsto U Filter.atTop (nhds U₀))
    (hsub : ∀ᶠ i : ℕ in Filter.atTop,
      g (seq i) ≤ 2 * U i * Real.sqrt (c * (seq i : ℝ))) :
    Filter.liminf
        (fun n : ℕ ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop ≤
      Real.sqrt 6 / Real.pi * U₀ := by
  let f : ℕ → ℝ := fun n ↦ g n / Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)
  let w : ℕ → ℝ := fun i ↦
    U i * (2 * Real.sqrt (c * (seq i : ℝ)) /
      Real.log (Fintype.card (Nat.Partition ⌊c * (seq i : ℝ)⌋₊) : ℝ))
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds (Real.sqrt 6 / Real.pi * U₀)) := by
    simpa only [mul_comm U₀, Function.comp_def] using
      hU.mul ((tendsto_two_mul_sqrt_div_log_card_partition_floor hc).comp hseq)
  have hev : ∀ᶠ i : ℕ in Filter.atTop, f (seq i) ≤ w i := by
    filter_upwards [hsub, hseq.eventually (eventually_two_le_floor_mul hc)] with i hi hfl
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Nat.Partition ⌊c * (seq i : ℝ)⌋₊) : ℝ) :=
      (log_card_partition_pos hfl).le
    refine (div_le_div_of_nonneg_right hi hlog_nn).trans_eq ?_
    dsimp only [w]
    ring
  have hf_cobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (f ∘ seq) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (hseq.eventually (eventually_div_log_card_partition_floor_nonneg c hg_nonneg))
  have hf_bdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (f ∘ seq) := by
    obtain ⟨B, hB⟩ := hw_lim.isBoundedUnder_le
    refine Filter.isBoundedUnder_of_eventually_le (a := B) ?_
    filter_upwards [hB, hev] with i hBi hwi
    exact hwi.trans hBi
  have hf_cobdd_map : Filter.IsCoboundedUnder (· ≥ ·) (Filter.map seq Filter.atTop) f := by
    obtain ⟨B, hB⟩ := hw_lim.isBoundedUnder_le
    refine Filter.isCoboundedUnder_ge_of_eventually_le (Filter.map seq Filter.atTop) (x := B) ?_
    rw [Filter.eventually_map]
    filter_upwards [hB, hev] with i hBi hwi
    exact hwi.trans hBi
  calc Filter.liminf f Filter.atTop
      ≤ Filter.liminf (f ∘ seq) Filter.atTop :=
        hseq.liminf_le_liminf_comp hf_cobdd_map
          (isBoundedUnder_ge_div_log_card_partition_floor hc hg_nonneg)
    _ ≤ Filter.limsup (f ∘ seq) Filter.atTop :=
        Filter.liminf_le_limsup hf_bdd_le
          (hseq.isBoundedUnder_comp (isBoundedUnder_ge_div_log_card_partition_floor hc hg_nonneg))
    _ ≤ Filter.limsup w Filter.atTop :=
        Filter.limsup_le_limsup hev hf_cobdd_le hw_lim.isBoundedUnder_le
    _ = Real.sqrt 6 / Real.pi * U₀ := hw_lim.limsup_eq

end PartitionRatioTransfer

end Papers.arxiv_2104_02692
