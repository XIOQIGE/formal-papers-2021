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

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

/-!
# Pigeonhole Lower Bound Counterexamples and Sharp Repairs

This module formalizes the pigeonhole lower bound (``) from
Section 3 of *Exact Limit Theorems for Restricted Integer Partitions* (`arXiv:2104.02692v1`) by
Asaf Cohen and Asaf Shapira, establishing counterexamples to the unguarded statement in the source
paper together with both the exact non-asymptotic repair and the uniform positive-density
$o_n(1)$ repair. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_02692.pigeonhole_counterexample_card_one`: counterexample at $|A| = 1$
  ($m = 2$, $A = \{2\}$), where $p_A(n) = 0$ on the entire target interval.
- `Papers.arxiv_2104_02692.pigeonhole_counterexample_vanishing_density`: counterexample to an
  unguarded $o_n(1)$ remainder depending only on $n$ when $|A| / m \to 0$.
- `Papers.arxiv_2104_02692.exists_restrictedCount_pigeonhole_lower_bound`: exact non-asymptotic
  lower bound on $\log p_A(n)$ valid for all $A \subseteq \{1, \dots, m\}$ with $|A| \ge 2$.
- `Papers.arxiv_2104_02692.exists_tendsto_zero_pigeonhole_lower_bound`: repaired $o_n(1)$ lower
  bound under a uniform positive density lower bound $\beta = |A| / m \ge \beta_0 > 0$.

## Source correspondence

- `main.tex` (``, p. 13):
  `pigeonhole_counterexample_card_one`, `pigeonhole_counterexample_vanishing_density`,
  `exists_restrictedCount_pigeonhole_lower_bound`, `exists_tendsto_zero_pigeonhole_lower_bound`.

## Formalization notes

See `Papers/arxiv_2104_02692/README.md` (`## Formalization Notes`) for full details of the two
counterexamples and repairs for ``.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition
open scoped BigOperators

/-! ### Pigeonhole Lower Bound: Counterexamples and Sharp Repairs -/

section Pigeonhole

/-- Counterexample at $|A| = 1$: for $m = 2$ and $A = \{2\} \subseteq \{1, 2\}$ ($\beta = 1 / 2$),
$n = 1$ witnesses that the integer target interval
$[\beta^2 m^2 / 4, \beta (1 - \beta / 4) m^2] = [1 / 4, 7 / 4]$ is nonempty, and every integer $n$
in this interval satisfies $p_A(n) = 0$. -/
theorem pigeonhole_counterexample_card_one :
    ((({2} : Finset ℕ) : Set ℕ) ⊆ Set.Icc 1 2) ∧ ({2} : Finset ℕ).card = 1 ∧
      (((({2} : Finset ℕ).card : ℝ) / 2) ^ 2 * (2 : ℝ) ^ 2 / 4 ≤ (1 : ℝ) ∧
        (1 : ℝ) ≤ ((({2} : Finset ℕ).card : ℝ) / 2) *
          (1 - ((({2} : Finset ℕ).card : ℝ) / 2) / 4) * (2 : ℝ) ^ 2) ∧
      ∀ n : ℕ,
        ((({2} : Finset ℕ).card : ℝ) / 2) ^ 2 * (2 : ℝ) ^ 2 / 4 ≤ (n : ℝ) →
        (n : ℝ) ≤ ((({2} : Finset ℕ).card : ℝ) / 2) *
          (1 - ((({2} : Finset ℕ).card : ℝ) / 2) / 4) * (2 : ℝ) ^ 2 →
        restrictedCount (({2} : Finset ℕ) : Set ℕ) n = 0 := by
  refine ⟨fun x hx ↦ ?_, rfl, ⟨by norm_num, by norm_num⟩, fun n hlo hhi ↦ ?_⟩
  · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by decide, by decide⟩
  · have hcard : (({2} : Finset ℕ).card : ℝ) = 1 := by norm_num
    rw [hcard] at hlo hhi
    have h1 : 0 < n := Nat.cast_pos.mp (by linarith : (0 : ℝ) < n)
    have h2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    obtain rfl : n = 1 := by omega
    rw [Finset.coe_singleton, restrictedCount_singleton (by decide : 1 ≤ 2)]; decide

private lemma eq_of_sum_mul_pow_eq {B : ℕ} :
    ∀ {s : ℕ} {x y : ℕ → ℕ},
      (∀ j < s, x j < B) → (∀ j < s, y j < B) →
      ∑ j ∈ Finset.range s, x j * B ^ j = ∑ j ∈ Finset.range s, y j * B ^ j →
      ∀ j < s, x j = y j
  | 0, _, _, _, _, _, j, hj => by omega
  | s + 1, x, y, hx, hy, hsum, j, hj => by
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.range (s + 1), f i * B ^ i =
          (∑ i ∈ Finset.range s, f (i + 1) * B ^ i) * B + f 0 := fun f ↦ by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
      exact congrArg (· + f 0)
        (Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ, ← mul_assoc])
    rw [hsplit x, hsplit y] at hsum
    have hx0 := hx 0 (Nat.succ_pos s)
    have hy0 := hy 0 (Nat.succ_pos s)
    have hQ : ∑ i ∈ Finset.range s, x (i + 1) * B ^ i =
        ∑ i ∈ Finset.range s, y (i + 1) * B ^ i := by nlinarith
    rcases j with _ | j
    · nlinarith
    · exact eq_of_sum_mul_pow_eq
        (fun i hi ↦ hx (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ hy (i + 1) (Nat.succ_lt_succ hi))
        hQ j (Nat.lt_of_succ_lt_succ hj)

private lemma injOn_sub_pow_range {s : ℕ} (hs : 2 ≤ s) :
    Set.InjOn (fun j ↦ (s + 2) * (s + 1) ^ s - (s + 1) ^ j) (Finset.range s) := by
  intro i hi j hj hij
  have hm_gt : (s + 1) ^ s < (s + 2) * (s + 1) ^ s := by
    have := Nat.one_le_pow s (s + 1) (by omega); nlinarith
  have hbi := (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hi).le).trans_lt hm_gt
  have hbj := (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le).trans_lt hm_gt
  have eq1 := Nat.sub_add_cancel hbi.le
  have eq2 := Nat.sub_add_cancel hbj.le
  have hpow_eq : (s + 1) ^ i = (s + 1) ^ j := by
    have hij' :
        (s + 2) * (s + 1) ^ s - (s + 1) ^ i = (s + 2) * (s + 1) ^ s - (s + 1) ^ j := hij
    omega
  exact Nat.pow_right_injective (by omega : 1 < s + 1) hpow_eq

private lemma subsingleton_partitions_base_set {s n : ℕ} (hs : 2 ≤ s)
    (hn : n < s * ((s + 2) * (s + 1) ^ s)) :
    let B := s + 1
    let m := (s + 2) * B ^ s
    let A : Finset ℕ := (Finset.range s).image fun j ↦ m - B ^ j
    {p : Nat.Partition n | ∀ a ∈ p.parts, a ∈ (A : Set ℕ)}.Subsingleton := by
  intro B m A p₁ hp₁ p₂ hp₂
  have hBs_pos : 1 ≤ B ^ s := Nat.one_le_pow s B (by omega)
  have hm_gt : B ^ s < m := by dsimp only [m]; nlinarith
  have hg_le : ∀ j < s, B ^ j ≤ B ^ s := fun j hj ↦ Nat.pow_le_pow_right (by omega) hj.le
  have hg_inj : Set.InjOn (fun j ↦ m - B ^ j) (Finset.range s) := injOn_sub_pow_range hs
  have hlb_sum : ∀ p : Nat.Partition n, (∀ a ∈ p.parts, a ∈ (A : Set ℕ)) →
      p.parts.card * ((s + 1) * B ^ s) ≤ n := fun p hp ↦ by
    have hlb : ∀ a ∈ p.parts, (s + 1) * B ^ s ≤ a := fun a ha ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hp a ha))
      have hjs := hg_le j (Finset.mem_range.mp hj)
      have hm_eq : m = (s + 1) * B ^ s + B ^ s := by dsimp only [m]; ring
      omega
    simpa [p.parts_sum] using p.parts.card_nsmul_le_sum hlb
  have hub_sum : ∀ p : Nat.Partition n, (∀ a ∈ p.parts, a ∈ (A : Set ℕ)) →
      n ≤ p.parts.card * m := fun p hp ↦ by
    have hub : ∀ a ∈ p.parts, a ≤ m := fun a ha ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hp a ha))
      exact Nat.sub_le m _
    simpa [p.parts_sum] using p.parts.sum_le_card_nsmul m hub
  have hcard_le_s : ∀ p : Nat.Partition n, (∀ a ∈ p.parts, a ∈ (A : Set ℕ)) →
      p.parts.card ≤ s := fun p hp ↦ by
    have hsum_ge := hlb_sum p hp
    by_contra hgt
    have hge2 := Nat.mul_le_mul_right ((s + 1) * B ^ s) (by omega : s + 1 ≤ p.parts.card)
    have hlt_sq : s * ((s + 2) * B ^ s) < (s + 1) * ((s + 1) * B ^ s) := by nlinarith
    have hn' : n < s * ((s + 2) * B ^ s) := hn
    omega
  have hc₁ := hcard_le_s p₁ hp₁
  have hc₂ := hcard_le_s p₂ hp₂
  have hcard_eq : p₁.parts.card = p₂.parts.card := by
    have u1 := hub_sum p₁ hp₁; have u2 := hub_sum p₂ hp₂
    have l1 := hlb_sum p₁ hp₁; have l2 := hlb_sum p₂ hp₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 := (Nat.mul_le_mul_right ((s + 1) * B ^ s) hlt).trans l2
      dsimp only [m] at u1; nlinarith
    · have hle2 := (Nat.mul_le_mul_right ((s + 1) * B ^ s) hgt).trans l1
      dsimp only [m] at u2; nlinarith
  have hdigit_id : ∀ p : Nat.Partition n, (∀ a ∈ p.parts, a ∈ (A : Set ℕ)) →
      n + ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * B ^ j = p.parts.card * m :=
    fun p hp ↦ by
      have hsub : p.parts.toFinset ⊆ A := fun a ha ↦
        Finset.mem_coe.mp (hp a (Multiset.mem_toFinset.mp ha))
      have hsum_n : ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * (m - B ^ j) = n := by
        calc ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * (m - B ^ j)
            = ∑ a ∈ A, p.parts.count a * a :=
              (Finset.sum_image (f := fun a ↦ p.parts.count a * a) hg_inj).symm
          _ = ∑ a ∈ p.parts.toFinset, p.parts.count a * a :=
              (Finset.sum_subset hsub fun a _ ha ↦ by
                rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha),
                  zero_mul]).symm
          _ = ∑ a ∈ p.parts.toFinset, p.parts.count a • a := by simp_rw [smul_eq_mul]
          _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
          _ = n := p.parts_sum
      have hsum_c : ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) = p.parts.card := by
        rw [← Finset.sum_image (f := fun a ↦ p.parts.count a) hg_inj,
          ← Finset.sum_subset hsub (fun a _ ha ↦
            Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha)),
          Multiset.toFinset_sum_count_eq]
      calc n + ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * B ^ j
          = (∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * (m - B ^ j)) +
              ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * B ^ j := by rw [hsum_n]
        _ = ∑ j ∈ Finset.range s, p.parts.count (m - B ^ j) * m := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hle_m : B ^ j ≤ m := (hg_le j (Finset.mem_range.mp hj)).trans hm_gt.le
            rw [← Nat.mul_add, Nat.sub_add_cancel hle_m]
        _ = p.parts.card * m := by rw [← Finset.sum_mul, hsum_c]
  have hsum_eq :
      ∑ j ∈ Finset.range s, p₁.parts.count (m - B ^ j) * B ^ j =
        ∑ j ∈ Finset.range s, p₂.parts.count (m - B ^ j) * B ^ j := by
    have id1 := hdigit_id p₁ hp₁; have id2 := hdigit_id p₂ hp₂
    rw [hcard_eq] at id1; omega
  have hcnt_lt : ∀ (p : Nat.Partition n), p.parts.card ≤ s → ∀ j < s,
      p.parts.count (m - B ^ j) < B := fun p hc _ _ ↦
    ((Multiset.count_le_card _ _).trans hc).trans_lt (Nat.lt_succ_self s)
  have hcnt_eq := eq_of_sum_mul_pow_eq (hcnt_lt p₁ hc₁) (hcnt_lt p₂ hc₂) hsum_eq
  refine Nat.Partition.ext (Multiset.ext.mpr fun a ↦ ?_)
  by_cases ha : a ∈ A
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact hcnt_eq j (Finset.mem_range.mp hj)
  · rw [Multiset.count_eq_zero.mpr fun hap ↦ ha (Finset.mem_coe.mp (hp₁ a hap)),
      Multiset.count_eq_zero.mpr fun hap ↦ ha (Finset.mem_coe.mp (hp₂ a hap))]

/-- Counterexample to an unguarded $o_n(1)$ remainder even when $|A| \ge 2$: no universal function
$r : \mathbb{N} \to \mathbb{R}$ with $r(n) \to 0$ as $n \to \infty$ can satisfy, for all $m \ge 1$
and all $A \subseteq \{1, \dots, m\}$ with $|A| \ge 2$, the existence of
$n \in [\beta^2 m^2 / 4, \beta (1 - \beta / 4) m^2]$ ($\beta = |A| / m$) with
$(2 \log 2 - r(n)) \sqrt{\beta n / (1 - \beta / 4)} \le \log p_A(n)$. -/
theorem pigeonhole_counterexample_vanishing_density :
    ¬ ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ A : Finset ℕ, (↑A : Set ℕ) ⊆ Set.Icc 1 m → 2 ≤ A.card →
        let β : ℝ := (A.card : ℝ) / (m : ℝ)
        ∃ n : ℕ, β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 ∧
          (2 * Real.log 2 - r n) * Real.sqrt (β * (n : ℝ) / (1 - β / 4)) ≤
            Real.log (restrictedCount (A : Set ℕ) n : ℝ) := by
  rintro ⟨r, hr, hclaim⟩
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hr.eventually (gt_mem_nhds hlog2))
  let s : ℕ := 2 * (N₀ + 1)
  let B : ℕ := s + 1
  let m : ℕ := (s + 2) * B ^ s
  let A : Finset ℕ := (Finset.range s).image fun j ↦ m - B ^ j
  have hs2 : 2 ≤ s := by dsimp only [s]; omega
  have hBs_pos : 1 ≤ B ^ s := Nat.one_le_pow s B (by omega)
  have hm_gt : B ^ s < m := by dsimp only [m]; nlinarith
  have hm1 : 1 ≤ m := by omega
  have hA_sub : (↑A : Set ℕ) ⊆ Set.Icc 1 m := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hjs : B ^ j ≤ B ^ s := Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le
    exact ⟨by omega, Nat.sub_le m _⟩
  have hA_card : A.card = s :=
    (Finset.card_image_of_injOn (injOn_sub_pow_range hs2)).trans (Finset.card_range s)
  obtain ⟨n, hn_lo, hn_hi, hn_ineq⟩ := hclaim m hm1 A hA_sub (hA_card ▸ hs2)
  rw [hA_card] at hn_lo hn_hi hn_ineq
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < (s : ℝ) / (m : ℝ) := _root_.div_pos hs_pos hm_pos
  have hβ_lt : (s : ℝ) / (m : ℝ) < 1 :=
    (div_lt_one hm_pos).mpr (by exact_mod_cast (by dsimp only [m]; nlinarith : s < m))
  have hlhs_sq : ((s : ℝ) / (m : ℝ)) ^ 2 * (m : ℝ) ^ 2 / 4 = ((N₀ + 1 : ℕ) : ℝ) ^ 2 := by
    have hs_cast : (s : ℝ) = 2 * ((N₀ + 1 : ℕ) : ℝ) := by dsimp only [s]; push_cast; ring
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hm_pos.ne'), hs_cast]; ring
  rw [hlhs_sq] at hn_lo
  have hN1_sq : (N₀ : ℝ) + 1 ≤ ((N₀ + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  have hn_ge_N₀ : N₀ ≤ n := (Nat.cast_lt.mp (by linarith : (N₀ : ℝ) < (n : ℝ))).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hn_lt_sm : n < s * m := by
    have h1 : ((s : ℝ) / (m : ℝ)) * (1 - ((s : ℝ) / (m : ℝ)) / 4) * (m : ℝ) ^ 2 <
        (s : ℝ) * (m : ℝ) := by
      have hsimp : ((s : ℝ) / (m : ℝ)) * (1 - ((s : ℝ) / (m : ℝ)) / 4) * (m : ℝ) ^ 2 =
          (s : ℝ) * (m : ℝ) - (s : ℝ) ^ 2 / 4 := by field_simp [hm_pos.ne']
      rw [hsimp]; nlinarith
    exact_mod_cast hn_hi.trans_lt h1
  have hrc_le : restrictedCount (A : Set ℕ) n ≤ 1 := by
    rw [restrictedCount_def, Set.ncard_le_one_iff_subsingleton]
    exact subsingleton_partitions_base_set hs2 hn_lt_sm
  have hlog_zero : Real.log (restrictedCount (A : Set ℕ) n : ℝ) = 0 := by
    interval_cases restrictedCount (A : Set ℕ) n <;> simp
  rw [hlog_zero] at hn_ineq
  have hr_lt : r n < 2 * Real.log 2 := hN₀ n hn_ge_N₀
  have hsqrt_pos : 0 < Real.sqrt (((s : ℝ) / (m : ℝ)) * (n : ℝ) /
      (1 - ((s : ℝ) / (m : ℝ)) / 4)) :=
    Real.sqrt_pos.mpr (_root_.div_pos (mul_pos hβ_pos hn_pos) (by linarith))
  linarith [mul_pos (by linarith : 0 < 2 * Real.log 2 - r n) hsqrt_pos]

private lemma strictMono_fin_add_le {s : ℕ} {f : Fin s → ℕ} (hf : StrictMono f) :
    ∀ (d a : ℕ) (had : a + d < s) (ha : a < s), f ⟨a, ha⟩ + d ≤ f ⟨a + d, had⟩
  | 0, _, _, _ => by simp
  | d + 1, a, had, ha => by
    have hmid : a + d < s := Nat.lt_of_succ_lt had
    have ih := strictMono_fin_add_le hf d a hmid ha
    have hstep : f ⟨a + d, hmid⟩ < f ⟨a + (d + 1), had⟩ := hf (by simp [Fin.lt_def])
    omega

private lemma strictMono_fin_add_sub_le {s : ℕ} {f : Fin s → ℕ} (hf : StrictMono f)
    {a b : ℕ} (hb : b < s) (hab : a ≤ b) :
    f ⟨a, hab.trans_lt hb⟩ + (b - a) ≤ f ⟨b, hb⟩ := by
  have h := strictMono_fin_add_le hf (b - a) a (by omega) (hab.trans_lt hb)
  simpa [Nat.add_sub_of_le hab] using h

private lemma pow_two_le_central_choose_pred {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) ≤ 2 * (2 * k + 1) * ((2 * k - 1).choose (k - 1)) := by
  have hpas : (2 * k).choose k = 2 * ((2 * k - 1).choose (k - 1)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    have h2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [h2, Nat.add_sub_cancel, h1, Nat.choose_succ_succ (2 * j + 1) j,
      Nat.choose_symm_of_eq_add (show 2 * j + 1 = j + (j + 1) by ring)]
    simp only [Nat.succ_eq_add_one, two_mul]
  calc 2 ^ (2 * k)
      = ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i := (Nat.sum_range_choose (2 * k)).symm
    _ ≤ ∑ _i ∈ Finset.range (2 * k + 1), (2 * k).choose k := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [Nat.mul_div_right k (by decide : 0 < 2)] using Nat.choose_le_middle i (2 * k)
    _ = 2 * (2 * k + 1) * ((2 * k - 1).choose (k - 1)) := by simp [hpas]; ring

private lemma count_sum_replicate_of_injective {k : ℕ} {w : Fin k → ℕ} (hw : Function.Injective w)
    (x : Fin k → ℕ) (i : Fin k) :
    (∑ j : Fin k, Multiset.replicate (x j) (w j)).count (w i) = x i := by
  rw [Multiset.count_sum', Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp only [Multiset.count_replicate]
    split_ifs with h; · exact (hji (hw h)).elim
    · rfl
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma replicate_pair_injective {k : ℕ} {u v : Fin k → ℕ} (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) :
    Function.Injective (fun xy : (Fin k → ℕ) × (Fin k → ℕ) ↦
      (∑ j : Fin k, Multiset.replicate (xy.1 j) (u j)) +
        (∑ j : Fin k, Multiset.replicate (xy.2 j) (v j))) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
  dsimp only at hEq
  have hcu : ∀ (x y : Fin k → ℕ) (i : Fin k),
      ((∑ j, Multiset.replicate (x j) (u j)) +
        (∑ j, Multiset.replicate (y j) (v j))).count (u i) = x i := fun x y i ↦ by
    rw [Multiset.count_add, count_sum_replicate_of_injective hu, Multiset.count_sum',
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [Multiset.count_replicate]; split_ifs with h
        · exact (huv i j h.symm).elim
        · rfl, add_zero]
  have hcv : ∀ (x y : Fin k → ℕ) (i : Fin k),
      ((∑ j, Multiset.replicate (x j) (u j)) +
        (∑ j, Multiset.replicate (y j) (v j))).count (v i) = y i := fun x y i ↦ by
    rw [Multiset.count_add, Multiset.count_sum',
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [Multiset.count_replicate]; split_ifs with h
        · exact (huv j i h).elim
        · rfl, count_sum_replicate_of_injective hv, zero_add]
  ext i <;> dsimp only
  · rw [← hcu x₁ y₁ i, ← hcu x₂ y₂ i, hEq]
  · rw [← hcv x₁ y₁ i, ← hcv x₂ y₂ i, hEq]

private lemma pigeonhole_sum_interval_bounds {s m S : ℕ} (hm : 1 ≤ m) (hs2 : 2 ≤ s)
    (hsm : s ≤ m) (hlo : (s / 2) * (s - s / 2 + 2) ≤ S)
    (hhi : S ≤ (s / 2) * (m - (s - s / 2)) + (s / 2) * m) :
    let β : ℝ := (s : ℝ) / (m : ℝ)
    1 ≤ S ∧ S ≤ m ^ 2 ∧ β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (S : ℝ) ∧
      (S : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 := by
  let k := s / 2
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hs_sq_le : s ^ 2 ≤ 4 * (k * (s - k + 2)) := by
    rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
    · have hs_eq : s = 2 * k := by have := Nat.div_add_mod s 2; dsimp only [k]; omega
      rw [show s - k = k by omega, hs_eq]; nlinarith
    · have hs_eq : s = 2 * k + 1 := by have := Nat.div_add_mod s 2; dsimp only [k]; omega
      rw [show s - k = k + 1 by omega, hs_eq]; nlinarith
  let β : ℝ := (s : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hβ_sq : β ^ 2 * (m : ℝ) ^ 2 / 4 = (s : ℝ) ^ 2 / 4 := by
    dsimp only [β]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hm_pos.ne')]
  have hβ_hi : β * (1 - β / 4) * (m : ℝ) ^ 2 = (s : ℝ) * (m : ℝ) - (s : ℝ) ^ 2 / 4 := by
    dsimp only [β]; field_simp [hm_pos.ne']
  have hlo_real : β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (S : ℝ) := by
    rw [hβ_sq]
    have hcast : (s : ℝ) ^ 2 ≤ 4 * (S : ℝ) := by
      exact_mod_cast hs_sq_le.trans (Nat.mul_le_mul_left 4 hlo)
    linarith
  have hhi_real : (S : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 := by
    rw [hβ_hi]
    have hc := (Nat.cast_le (α := ℝ)).mpr hhi
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (Nat.div_le_self s 2)] at hc
    let δ : ℝ := (s : ℝ) / 2 - (k : ℝ)
    have hδ0 : 0 ≤ δ := by
      have : (2 * k : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.mul_div_le s 2
      dsimp only [δ]; linarith
    have hδ1 : δ ≤ 1 / 2 := by
      have : (s : ℝ) ≤ 2 * (k : ℝ) + 1 := by
        have := Nat.div_add_mod s 2; have := Nat.mod_lt s (by decide : 0 < 2)
        dsimp only [k]; exact_mod_cast (by omega : s ≤ 2 * (s / 2) + 1)
      dsimp only [δ]; linarith
    change (S : ℝ) ≤ (k : ℝ) * ((m : ℝ) - ((s : ℝ) - (k : ℝ))) + (k : ℝ) * (m : ℝ) at hc
    rw [show (k : ℝ) = (s : ℝ) / 2 - δ by dsimp only [δ]; ring] at hc
    nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hS_m2 : S ≤ m ^ 2 := by
    have : (S : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [hβ_hi] at hhi_real; nlinarith [show (s : ℝ) ≤ (m : ℝ) by exact_mod_cast hsm]
    exact_mod_cast this
  exact ⟨by dsimp only [k] at hk1; nlinarith, hS_m2, hlo_real, hhi_real⟩

private lemma exists_pigeonhole_sum_count {m : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : (↑A : Set ℕ) ⊆ Set.Icc 1 m) (hcard : 2 ≤ A.card) :
    let s := A.card
    let k := s / 2
    let β : ℝ := (s : ℝ) / (m : ℝ)
    ∃ n : ℕ, β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 ∧
      ((2 * k - 1).choose (k - 1)) ^ 2 ≤ m ^ 2 * restrictedCount (A : Set ℕ) n := by
  classical
  let s : ℕ := A.card
  let k : ℕ := s / 2
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have h2k_le : 2 * k ≤ s := Nat.mul_div_le s 2
  have hs_le_m : s ≤ m := by
    have hsub : A ⊆ Finset.Icc 1 m := fun x hx ↦ Finset.mem_Icc.mpr (hA (Finset.mem_coe.mpr hx))
    simpa [s, Nat.card_Icc] using Finset.card_le_card hsub
  let e : Fin s ≃o A := A.orderIsoOfFin rfl
  have he_strict : StrictMono (fun i : Fin s ↦ (e i).1) := fun _ _ hij ↦ e.strictMono hij
  have he_Icc : ∀ i : Fin s, 1 ≤ (e i).1 ∧ (e i).1 ≤ m := fun i ↦ hA (e i).2
  let u : Fin k → ℕ := fun j ↦ (e ⟨j.1, by omega⟩).1
  let v : Fin k → ℕ := fun j ↦ (e ⟨s - k + j.1, by omega⟩).1
  have hu_bounds : ∀ j : Fin k, 1 ≤ u j ∧ u j ≤ m - (s - k) := fun j ↦ by
    have hstep :=
      strictMono_fin_add_sub_le he_strict (a := j.1) (b := s - 1) (by omega) (by omega)
    exact ⟨(he_Icc ⟨j.1, by omega⟩).1,
      by have := (he_Icc ⟨s - 1, by omega⟩).2; dsimp only [u]; omega⟩
  have hv_bounds : ∀ j : Fin k, s - k + 1 ≤ v j ∧ v j ≤ m := fun j ↦ by
    have hstep := strictMono_fin_add_sub_le he_strict (a := 0) (b := s - k + j.1)
      (by omega) (Nat.zero_le _)
    exact ⟨by have := (he_Icc ⟨0, by omega⟩).1; dsimp only [v]; omega,
      (he_Icc ⟨s - k + j.1, by omega⟩).2⟩
  let W : Set (Fin k → ℕ) := {x : Fin k → ℕ | ∑ j, x j = k}
  have hW_fin : W.Finite :=
    (Set.Finite.pi fun _ : Fin k ↦ Set.finite_Iic k).subset fun x hx j _ ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hx
  have hW_ncard : W.ncard = (2 * k - 1).choose (k - 1) := by
    simpa only [W, show k + k - 1 = 2 * k - 1 by omega] using ncard_weakCompositions_fin hk1 k
  let Pset : Set ((Fin k → ℕ) × (Fin k → ℕ)) := W ×ˢ W
  have hP_fin : Pset.Finite := hW_fin.prod hW_fin
  let Pf : Finset ((Fin k → ℕ) × (Fin k → ℕ)) := hP_fin.toFinset
  have hPf_card : Pf.card = ((2 * k - 1).choose (k - 1)) ^ 2 := by
    rw [← Set.ncard_eq_toFinset_card Pset hP_fin, Set.ncard_prod, hW_ncard, sq]
  let partsOf : (Fin k → ℕ) × (Fin k → ℕ) → Multiset ℕ := fun xy ↦
    (∑ j : Fin k, Multiset.replicate (xy.1 j) (u j)) +
      (∑ j : Fin k, Multiset.replicate (xy.2 j) (v j))
  have hparts_mem : ∀ xy, ∀ a ∈ partsOf xy, a ∈ A := fun xy a ha ↦ by
    rcases Multiset.mem_add.mp ha with ha1 | ha2
    · obtain ⟨j, _, haj⟩ := Multiset.mem_sum.mp ha1
      rw [Multiset.eq_of_mem_replicate haj]; exact (e ⟨j.1, by omega⟩).2
    · obtain ⟨j, _, haj⟩ := Multiset.mem_sum.mp ha2
      rw [Multiset.eq_of_mem_replicate haj]; exact (e ⟨s - k + j.1, by omega⟩).2
  have hparts_inj : Function.Injective partsOf :=
    replicate_pair_injective
      (fun _ _ hij ↦ Fin.ext (Fin.mk.inj (e.injective (Subtype.ext hij))))
      (fun _ _ hij ↦ by
        have := Fin.mk.inj (e.injective (Subtype.ext hij)); exact Fin.ext (by omega))
      (fun _ _ hij ↦ by have := Fin.mk.inj (e.injective (Subtype.ext hij)); omega)
  let β : ℝ := (s : ℝ) / (m : ℝ)
  let sumOf : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun xy ↦ (partsOf xy).sum
  have hsum_range : ∀ xy ∈ Pset,
      1 ≤ sumOf xy ∧ sumOf xy ≤ m ^ 2 ∧
        β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (sumOf xy : ℝ) ∧
        (sumOf xy : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 := by
    rintro ⟨x, y⟩ ⟨hxW, hyW⟩
    have hx : ∑ j, x j = k := hxW
    have hy : ∑ j, y j = k := hyW
    have hsum_eq : sumOf (x, y) = ∑ j, x j * u j + ∑ j, y j * v j := by
      dsimp only [sumOf, partsOf]
      rw [Multiset.sum_add, Multiset.sum_sum, Multiset.sum_sum]
      simp [Multiset.sum_replicate]
    have hlo_nat : k * (s - k + 2) ≤ sumOf (x, y) := by
      have h1 : k * 1 ≤ ∑ j, x j * u j :=
        (show k * 1 = ∑ j, x j * 1 by rw [← Finset.sum_mul, hx]).trans_le
          (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hu_bounds j).1)
      have h2 : k * (s - k + 1) ≤ ∑ j, y j * v j :=
        (show k * (s - k + 1) = ∑ j, y j * (s - k + 1) by rw [← Finset.sum_mul, hy]).trans_le
          (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hv_bounds j).1)
      rw [hsum_eq]; nlinarith
    have hhi_nat : sumOf (x, y) ≤ k * (m - (s - k)) + k * m := by
      have h1 : ∑ j, x j * u j ≤ k * (m - (s - k)) :=
        (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hu_bounds j).2).trans_eq
          (by rw [← Finset.sum_mul, hx])
      have h2 : ∑ j, y j * v j ≤ k * m :=
        (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hv_bounds j).2).trans_eq
          (by rw [← Finset.sum_mul, hy])
      rw [hsum_eq]; omega
    exact pigeonhole_sum_interval_bounds hm hcard hs_le_m hlo_nat hhi_nat
  let I : Finset ℕ := (Finset.Icc 1 (m ^ 2)).filter fun n : ℕ ↦
    β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2
  have hI_card : I.card ≤ m ^ 2 :=
    (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hPf_nonempty : Pf.Nonempty :=
    Finset.card_pos.mp (by rw [hPf_card]; exact pow_pos (Nat.choose_pos (by omega)) 2)
  have hmaps_I : ∀ xy ∈ Pf, sumOf xy ∈ I := fun xy hxy ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hsum_range xy (hP_fin.mem_toFinset.mp hxy)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3, h4⟩
  have hI_nonempty : I.Nonempty :=
    let ⟨xy, hxy⟩ := hPf_nonempty
    ⟨sumOf xy, hmaps_I xy hxy⟩
  have hsum_fibers : Pf.card ≤ ∑ n ∈ I, restrictedCount (A : Set ℕ) n := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_I]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    let F : Finset ((Fin k → ℕ) × (Fin k → ℕ)) := Pf.filter fun xy ↦ sumOf xy = n
    let toPart : (Fin k → ℕ) × (Fin k → ℕ) → Nat.Partition n := fun xy ↦
      if h : sumOf xy = n then
        ⟨partsOf xy, fun ha ↦ (hA (Finset.mem_coe.mpr (hparts_mem xy _ ha))).1, h⟩
      else indiscrete n
    have hinj : Set.InjOn toPart (F : Set ((Fin k → ℕ) × (Fin k → ℕ))) := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      simp only [toPart, ha', hb', ↓reduceDIte] at hab
      exact hparts_inj (congrArg Nat.Partition.parts hab)
    rw [restrictedCount_def, ← Set.ncard_coe_finset F, ← hinj.ncard_image]
    refine Set.ncard_le_ncard (fun _ ⟨xy, hxy, hEq⟩ a ha ↦ ?_) (Set.toFinite _)
    subst hEq
    simp only [toPart, (Finset.mem_filter.mp (Finset.mem_coe.mp hxy)).2, ↓reduceDIte] at ha
    exact Finset.mem_coe.mpr (hparts_mem xy a ha)
  obtain ⟨n, hnI, hn_max⟩ :=
    I.exists_max_image (fun n ↦ restrictedCount (A : Set ℕ) n) hI_nonempty
  obtain ⟨_, hn_bounds⟩ := Finset.mem_filter.mp hnI
  refine ⟨n, hn_bounds.1, hn_bounds.2, (hPf_card ▸ hsum_fibers).trans ?_⟩
  exact (Finset.sum_le_sum fun x hx ↦ hn_max x hx).trans
    (by simpa using Nat.mul_le_mul_right _ hI_card)

/-- Sharp non-asymptotic pigeonhole lower bound: for every $m \ge 1$ and every finite subset
$A \subseteq \{1, \dots, m\}$ with $|A| \ge 2$ and $\beta = |A| / m$, there exists an integer
$n \in [\beta^2 m^2 / 4, \beta (1 - \beta / 4) m^2]$ such that $1 \le p_A(n)$ and
$$2 \log 2 \sqrt{\frac{\beta n}{1 - \beta / 4}} - \log\bigl(16 (|A| + 1)^2 m^2\bigr)
  \le \log p_A(n)\;.$$ -/
theorem exists_restrictedCount_pigeonhole_lower_bound {m : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : (↑A : Set ℕ) ⊆ Set.Icc 1 m) (hcard : 2 ≤ A.card) :
    let β : ℝ := (A.card : ℝ) / (m : ℝ)
    ∃ n : ℕ, β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 ∧
      1 ≤ restrictedCount (A : Set ℕ) n ∧
      2 * Real.log 2 * Real.sqrt (β * (n : ℝ) / (1 - β / 4)) -
          Real.log (16 * ((A.card : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) ≤
        Real.log (restrictedCount (A : Set ℕ) n : ℝ) := by
  let s : ℕ := A.card
  let k : ℕ := s / 2
  let β : ℝ := (s : ℝ) / (m : ℝ)
  have hk1 : 1 ≤ k := by dsimp only [k, s]; omega
  have hs_le_m : s ≤ m := by
    have hsub : A ⊆ Finset.Icc 1 m := fun x hx ↦ Finset.mem_Icc.mpr (hA (Finset.mem_coe.mpr hx))
    simpa [s, Nat.card_Icc] using Finset.card_le_card hsub
  obtain ⟨n, hn_lo, hn_hi, hPf_le⟩ := exists_pigeonhole_sum_count hm hA hcard
  have hch_pos : 1 ≤ ((2 * (A.card / 2) - 1).choose (A.card / 2 - 1)) ^ 2 :=
    pow_pos (Nat.choose_pos (by omega)) 2
  have hrc_pos : 1 ≤ restrictedCount (A : Set ℕ) n := by
    by_contra h0
    have hz : restrictedCount (A : Set ℕ) n = 0 := by omega
    have hPf_le' : ((2 * (A.card / 2) - 1).choose (A.card / 2 - 1)) ^ 2 ≤
        m ^ 2 * restrictedCount (A : Set ℕ) n := hPf_le
    rw [hz, mul_zero] at hPf_le'; omega
  have hpow_nat : 2 ^ (2 * s) ≤ 16 * (s + 1) ^ 2 * m ^ 2 * restrictedCount (A : Set ℕ) n := by
    have hsq := Nat.pow_le_pow_left (pow_two_le_central_choose_pred hk1) 2
    have h4k : 2 ^ (4 * k) = (2 ^ (2 * k)) ^ 2 := by rw [← pow_mul]; ring_nf
    have h2s_le : 2 * s ≤ 4 * k + 2 := by
      have := Nat.div_add_mod s 2; have := Nat.mod_lt s (by decide : 0 < 2)
      dsimp only [k]; omega
    have h2k1 : (2 * k + 1) ^ 2 ≤ (s + 1) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.mul_div_le s 2; dsimp only [k]; omega) 2
    have hsq' :
        2 ^ (4 * k) ≤ 4 * (2 * k + 1) ^ 2 * ((2 * k - 1).choose (k - 1)) ^ 2 := by
      rw [h4k]; exact hsq.trans_eq (by ring)
    calc 2 ^ (2 * s) ≤ 2 ^ (4 * k + 2) := Nat.pow_le_pow_right (by decide) h2s_le
      _ = 4 * 2 ^ (4 * k) := by rw [pow_add]; ring
      _ ≤ 4 * (4 * (2 * k + 1) ^ 2 * ((2 * k - 1).choose (k - 1)) ^ 2) :=
          Nat.mul_le_mul_left 4 hsq'
      _ ≤ 4 * (4 * (s + 1) ^ 2 * (m ^ 2 * restrictedCount (A : Set ℕ) n)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2k1) hPf_le)
      _ = 16 * (s + 1) ^ 2 * m ^ 2 * restrictedCount (A : Set ℕ) n := by ring
  refine ⟨n, hn_lo, hn_hi, hrc_pos, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hβ_le_one : β ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hs_le_m)
  have h1mβ4 : 0 < 1 - β / 4 := by linarith
  have hpow_real : (2 : ℝ) ^ (2 * s) ≤
      (16 * ((s : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) * (restrictedCount (A : Set ℕ) n : ℝ) := by
    exact_mod_cast hpow_nat
  have hlog_ineq := Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Nat.cast_mul, Nat.cast_ofNat]
    at hlog_ineq
  have hsqrt_le : Real.sqrt (β * (n : ℝ) / (1 - β / 4)) ≤ (s : ℝ) := by
    have hsq_le : β * (n : ℝ) / (1 - β / 4) ≤ (s : ℝ) ^ 2 := by
      rw [div_le_iff₀ h1mβ4]
      have hmul := mul_le_mul_of_nonneg_left hn_hi (by dsimp only [β]; positivity : 0 ≤ β)
      have hrhs : β * (β * (1 - β / 4) * (m : ℝ) ^ 2) = (s : ℝ) ^ 2 * (1 - β / 4) := by
        dsimp only [β]; field_simp [hm_pos.ne']
      linarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (Nat.cast_nonneg s))
  have hlog2_pos : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hmul_sqrt : 2 * Real.log 2 * Real.sqrt (β * (n : ℝ) / (1 - β / 4)) ≤
      2 * (s : ℝ) * Real.log 2 := by nlinarith
  dsimp only [s, β] at hlog_ineq hmul_sqrt ⊢
  linarith

private lemma tendsto_log_div_sqrt_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp :=
    (hbase.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  dsimp only [Function.comp_def]; rw [Real.log_sqrt (Nat.cast_nonneg n)]; ring

/-- Repaired $o_n(1)$ pigeonhole lower bound under uniform positive density $\beta_0 > 0$: there
exists $r : \mathbb{N} \to \mathbb{R}$ with $r(n) \to 0$ as $n \to \infty$ such that for all
$m \ge 1$ and all $A \subseteq \{1, \dots, m\}$ with $|A| \ge 2$ and $\beta = |A| / m \ge \beta_0$,
there exists $n \in [\beta^2 m^2 / 4, \beta (1 - \beta / 4) m^2]$ with $1 \le p_A(n)$ and
$(2 \log 2 - r(n)) \sqrt{\beta n / (1 - \beta / 4)} \le \log p_A(n)$. -/
theorem exists_tendsto_zero_pigeonhole_lower_bound {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ A : Finset ℕ, (↑A : Set ℕ) ⊆ Set.Icc 1 m → 2 ≤ A.card →
        β₀ ≤ (A.card : ℝ) / (m : ℝ) →
        let β : ℝ := (A.card : ℝ) / (m : ℝ)
        ∃ n : ℕ, β ^ 2 * (m : ℝ) ^ 2 / 4 ≤ (n : ℝ) ∧
          (n : ℝ) ≤ β * (1 - β / 4) * (m : ℝ) ^ 2 ∧
          1 ≤ restrictedCount (A : Set ℕ) n ∧
          (2 * Real.log 2 - r n) * Real.sqrt (β * (n : ℝ) / (1 - β / 4)) ≤
            Real.log (restrictedCount (A : Set ℕ) n : ℝ) := by
  let C : ℝ := max 1 (1024 / β₀ ^ 4)
  let r : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (Real.log C + 2 * Real.log (n : ℝ)) / Real.sqrt (β₀ * (n : ℝ))
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
        dsimp only [Function.comp_def]
        rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, one_div]
    have hcomb := (h1.const_mul (Real.log C / Real.sqrt β₀)).add
      (tendsto_log_div_sqrt_nat.const_mul (2 / Real.sqrt β₀))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn0 : n ≠ 0 := by omega
    have hsβ : Real.sqrt β₀ ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)).ne'
    simp only [r, hn0, ↓reduceIte, Real.sqrt_mul hβ₀.le]
    field_simp [hsβ, hsn]
  refine ⟨r, hr_lim, fun m hm A hA hcard hβ_ge ↦ ?_⟩
  obtain ⟨n, hn_lo, hn_hi, hrc_pos, hlog_lb⟩ :=
    exists_restrictedCount_pigeonhole_lower_bound hm hA hcard
  refine ⟨n, hn_lo, hn_hi, hrc_pos, ?_⟩
  let β : ℝ := (A.card : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs_le_m : A.card ≤ m := by
    have hsub : A ⊆ Finset.Icc 1 m := fun x hx ↦ Finset.mem_Icc.mpr (hA (Finset.mem_coe.mpr hx))
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hβ_le_one : β ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hs_le_m)
  have hn1 : 1 ≤ n := by
    have hsq : (1 : ℝ) ≤ β ^ 2 * (m : ℝ) ^ 2 / 4 := by
      have hc2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      have hsimp : β ^ 2 * (m : ℝ) ^ 2 / 4 = (A.card : ℝ) ^ 2 / 4 := by
        dsimp only [β]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hm_pos.ne')]
      rw [hsimp]; nlinarith
    exact_mod_cast hsq.trans hn_lo
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm2_le : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) / β₀ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hβ₀ 2)]
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ₀.le hβ_ge 2) (sq_nonneg (m : ℝ))
    linarith
  have harg_le : 16 * ((A.card : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 2 := by
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hs_real : (A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
    have hstep0 : 16 * ((A.card : ℝ) + 1) ^ 2 ≤ 64 * (m : ℝ) ^ 2 := by nlinarith
    have hstep1 : 16 * ((A.card : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 ≤ 64 * ((m : ℝ) ^ 2) ^ 2 :=
      (mul_le_mul_of_nonneg_right hstep0 (sq_nonneg _)).trans_eq (by ring)
    have hstep2 : 64 * ((m : ℝ) ^ 2) ^ 2 ≤ (1024 / β₀ ^ 4) * (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) hm2_le 2) (by norm_num)).trans_eq (by ring)
    exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hlog_err : Real.log (16 * ((A.card : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) ≤
      Real.log C + 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) harg_le).trans_eq
      (by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Nat.cast_ofNat])
  have hsqrt_ge : Real.sqrt (β₀ * (n : ℝ)) ≤ Real.sqrt (β * (n : ℝ) / (1 - β / 4)) :=
    Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_right hβ_ge hn_pos.le).trans <|
      le_div_self (by positivity) (by linarith) (by linarith [hβ₀.trans_le hβ_ge])
  have hr_nonneg : 0 ≤ r n := by
    simp only [r, hn0, ↓reduceIte]
    exact div_nonneg (add_nonneg (Real.log_nonneg hC1)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn1)))) (by positivity)
  have hr_prod : Real.log C + 2 * Real.log (n : ℝ) ≤
      r n * Real.sqrt (β * (n : ℝ) / (1 - β / 4)) := by
    have h0 : Real.log C + 2 * Real.log (n : ℝ) = r n * Real.sqrt (β₀ * (n : ℝ)) := by
      simp only [r, hn0, ↓reduceIte]
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [h0]; exact mul_le_mul_of_nonneg_left hsqrt_ge hr_nonneg
  linarith

end Pigeonhole

end Papers.arxiv_2104_02692
