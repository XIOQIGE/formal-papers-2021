module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02739.ModularRecursion

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divisor Criterion and Lower Bounds for $a_n$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
first part of Section 4 of Niccolò Castronuovo, *On the number of fixed points of the map
$\gamma$* (`arXiv:2102.02739`).

## Main declarations

* `F_sub_eq_one_of_exists_dvd`: if `0 ≤ x ≤ n - 1` and there exists `h ∣ x` with
  `2 * x + 1 ∣ 2 * n - 2 * h + 1`, then `F n (n - x) = 1`.
* `sdivFilter`, `aSeq`, `aSeq_le_F_rowSum`: finset and count `a_n` of entries `F_{n, n - x}`
  detected by the divisor criterion, together with the inequality `a_n ≤ F_n`.
* `oddDivisors`, `tauOdd`, `tau_le_aSeq`, `tau_two_mul_sub_one_le_aSeq`, `tauOdd_succ_le_aSeq`,
  `max_tau_le_aSeq`, `aSeq_ge_sum_tau_sub`, `aSeq_ge_sum_tau_sub_int`: lower bounds on `a_n` in
  terms of `τ(n)`, `τ(2n - 1)`, and `τ_o(n + 1)`.

## Source correspondence

* Section 4:
  * `\label{sdiv}`: `F_sub_eq_one_of_exists_dvd`.
  * `a_n ≤ F_n`: `sdivFilter`, `aSeq`, `aSeq_le_F_rowSum`.
  * `\label{disug}`: `tau_le_aSeq`, `tau_two_mul_sub_one_le_aSeq`, `tauOdd_succ_le_aSeq`,
    `max_tau_le_aSeq`, `aSeq_ge_sum_tau_sub`, `aSeq_ge_sum_tau_sub_int`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-- Sufficient divisor condition for `F n (n - x) = 1`: if `x < n` and there exists
`h ∣ x` such that `(2 * x + 1) ∣ (2 * n - 2 * h + 1)`, then `F n (n - x) = 1`. -/
theorem F_sub_eq_one_of_exists_dvd {n x h : ℕ} (hx : x < n)
    (hhx : h ∣ x) (hdvd : (2 * x + 1) ∣ (2 * n - 2 * h + 1)) : F n (n - x) = 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp [F_diag_eq_one]
  · have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hhx hx_pos
    have hh_le : h ≤ x := Nat.le_of_dvd hx_pos hhx
    have hkn : n - x ≤ n := by omega
    rw [F_eq_F_sub_mod hkn]
    have hsub1 : n - (n - x) = x := by omega
    have hsub2 : 2 * n - 2 * (n - x) + 1 = 2 * x + 1 := by omega
    rw [hsub1, hsub2]
    obtain ⟨j, hj⟩ := hdvd
    have hj_odd : Odd j := by
      rw [Nat.odd_iff]
      by_contra hne
      have hj_even : j % 2 = 0 := by omega
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hj_even
      ring_nf at hj; omega
    obtain ⟨j', rfl⟩ := hj_odd
    have hmod_eq : (n - x) % (2 * x + 1) = h := by
      have hrel : n - x = (2 * x + 1) * j' + h := by ring_nf at hj ⊢; omega
      rw [hrel, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : h < 2 * x + 1)]
    rw [hmod_eq]
    exact F_eq_one_of_dvd hx_pos hhx

/-- Non-vacuity witness for `F_sub_eq_one_of_exists_dvd` with `n = 8`, `x = 2`, `h = 1`. -/
theorem F_sub_eq_one_witness :
    2 < 8 ∧ 1 ∣ 2 ∧ (2 * 2 + 1) ∣ (2 * 8 - 2 * 1 + 1) ∧ F 8 (8 - 2) = 1 :=
  ⟨by omega, one_dvd 2, ⟨3, by norm_num⟩,
    F_sub_eq_one_of_exists_dvd (by omega) (one_dvd 2) ⟨3, by norm_num⟩⟩

/-- Finset of indices `x < n` satisfying the divisor condition for `F n (n - x) = 1`. -/
def sdivFilter (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun x ↦
    ∃ h ∈ Finset.range (x + 1), h ∣ x ∧ (2 * x + 1) ∣ (2 * n - 2 * h + 1))

theorem sdivFilter_def (n : ℕ) :
    sdivFilter n = (Finset.range n).filter (fun x ↦
      ∃ h ∈ Finset.range (x + 1), h ∣ x ∧ (2 * x + 1) ∣ (2 * n - 2 * h + 1)) := rfl

theorem mem_sdivFilter_iff {n x : ℕ} :
    x ∈ sdivFilter n ↔
      x < n ∧ ∃ h : ℕ, h ∣ x ∧ (2 * x + 1) ∣ (2 * n - 2 * h + 1) := by
  rw [sdivFilter_def, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hx ↦ ⟨fun ⟨h, _, hd1, hd2⟩ ↦ ⟨h, hd1, hd2⟩, ?_⟩
  rintro ⟨h, hd1, hd2⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · exact ⟨0, by simp, dvd_zero 0, by simp⟩
  · exact ⟨h, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hx_pos hd1)), hd1, hd2⟩

/-- Sequence `a_n` counting `x ∈ {0, ..., n - 1}` for which there exists `h ∣ x` with
`(2 * x + 1) ∣ (2 * n - 2 * h + 1)`. -/
def aSeq (n : ℕ) : ℕ := (sdivFilter n).card

theorem aSeq_def (n : ℕ) :
    aSeq n = ((Finset.range n).filter (fun x ↦
      ∃ h ∈ Finset.range (x + 1), h ∣ x ∧ (2 * x + 1) ∣ (2 * n - 2 * h + 1))).card := rfl

theorem aSeq_eq_card_sdivFilter (n : ℕ) : aSeq n = (sdivFilter n).card := rfl

/-- Lower bound `a_n ≤ F_n` for every `n : ℕ`. -/
theorem aSeq_le_F_rowSum (n : ℕ) : aSeq n ≤ F_rowSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aSeq_def]
  · let S := sdivFilter n
    have hsub : S.image (fun x ↦ n - x) ⊆ Finset.range (n + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      rw [mem_sdivFilter_iff] at hx
      rw [Finset.mem_range]; omega
    have hinj : Set.InjOn (fun x ↦ n - x) (S : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe, mem_sdivFilter_iff] at hx₁ hx₂
      dsimp at heq; omega
    calc aSeq n
      _ = S.card := rfl
      _ = (S.image (fun x ↦ n - x)).card := (Finset.card_image_of_injOn hinj).symm
      _ = ∑ _k ∈ S.image (fun x ↦ n - x), 1 := by simp
      _ = ∑ k ∈ S.image (fun x ↦ n - x), F n k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hx_lt, h, hhx, hdvd⟩ := mem_sdivFilter_iff.mp hx
          exact (F_sub_eq_one_of_exists_dvd hx_lt hhx hdvd).symm
      _ ≤ ∑ k ∈ Finset.range (n + 1), F n k := Finset.sum_le_sum_of_subset hsub
      _ = F_rowSum n := (F_rowSum_def n).symm

/-- Finset of odd divisors of `m`. -/
def oddDivisors (m : ℕ) : Finset ℕ := m.divisors.filter Odd

theorem oddDivisors_def (m : ℕ) : oddDivisors m = m.divisors.filter Odd := rfl

@[simp] theorem mem_oddDivisors_iff {m d : ℕ} :
    d ∈ oddDivisors m ↔ d ∣ m ∧ Odd d ∧ m ≠ 0 := by
  simp only [oddDivisors_def, Finset.mem_filter, Nat.mem_divisors]
  tauto

/-- Number of odd divisors `τ_o(m)` of `m`. -/
def tauOdd (m : ℕ) : ℕ := (oddDivisors m).card

theorem tauOdd_def (m : ℕ) : tauOdd m = (oddDivisors m).card := rfl

private def divSet1 (n : ℕ) : Finset ℕ := n.divisors.image (fun d ↦ n - d)
private def divSet2 (n : ℕ) : Finset ℕ := (2 * n - 1).divisors.image (fun m ↦ (m - 1) / 2)
private def divSet3 (n : ℕ) : Finset ℕ := (oddDivisors (n + 1)).image (fun m ↦ (m - 1) / 2)

private lemma divSet1_subset {n : ℕ} (hn : 1 ≤ n) : divSet1 n ⊆ sdivFilter n := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.mem_divisors] at hd
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hn
  have hd_le : d ≤ n := Nat.le_of_dvd hn hd.1
  rw [mem_sdivFilter_iff]
  refine ⟨by omega, d, Nat.dvd_sub hd.1 (dvd_refl d), ?_⟩
  have heq : 2 * n - 2 * d + 1 = 2 * (n - d) + 1 := by omega
  rw [heq]

private lemma divSet2_subset {n : ℕ} (hn : 1 ≤ n) : divSet2 n ⊆ sdivFilter n := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.mem_divisors] at hm
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.1 (by omega)
  have hm_le : m ≤ 2 * n - 1 := Nat.le_of_dvd (by omega) hm.1
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hne
    have hm_even : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2dvd : 2 ∣ 2 * n - 1 := dvd_trans hm_even hm.1
    omega
  obtain ⟨k, rfl⟩ := hm_odd
  rw [mem_sdivFilter_iff]
  refine ⟨by omega, 1, one_dvd _, ?_⟩
  have h1 : 2 * ((2 * k + 1 - 1) / 2) + 1 = 2 * k + 1 := by omega
  have h2 : 2 * n - 2 * 1 + 1 = 2 * n - 1 := by omega
  rw [h1, h2]
  exact hm.1

private lemma divSet3_subset {n : ℕ} (hn : 1 ≤ n) : divSet3 n ⊆ sdivFilter n := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  rw [mem_oddDivisors_iff] at hm
  obtain ⟨hm_dvd, ⟨k, rfl⟩, _⟩ := hm
  have hm_le : 2 * k + 1 ≤ n + 1 := Nat.le_of_dvd (by omega) hm_dvd
  rw [mem_sdivFilter_iff]
  have hx_eq : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hx_eq]
  refine ⟨by omega, k, dvd_refl k, ?_⟩
  have heq : 2 * n - 2 * k + 1 = 2 * (n + 1) - (2 * k + 1) := by omega
  rw [heq]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hm_dvd 2) (dvd_refl (2 * k + 1))

private lemma card_divSet1 {n : ℕ} (hn : 1 ≤ n) : (divSet1 n).card = n.divisors.card := by
  apply Finset.card_image_of_injOn
  intro d₁ hd₁ d₂ hd₂ heq
  rw [Finset.mem_coe, Nat.mem_divisors] at hd₁ hd₂
  have h1 := Nat.le_of_dvd hn hd₁.1
  have h2 := Nat.le_of_dvd hn hd₂.1
  dsimp at heq; omega

private lemma card_divSet2 {n : ℕ} (hn : 1 ≤ n) :
    (divSet2 n).card = (2 * n - 1).divisors.card := by
  apply Finset.card_image_of_injOn
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, Nat.mem_divisors] at hm₁ hm₂
  have h1 : Odd m₁ := by
    rw [Nat.odd_iff]; by_contra hne
    have : 2 ∣ 2 * n - 1 := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm₁.1; omega
  have h2 : Odd m₂ := by
    rw [Nat.odd_iff]; by_contra hne
    have : 2 ∣ 2 * n - 1 := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm₂.1; omega
  obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, rfl⟩ := h2
  dsimp at heq; omega

private lemma card_divSet3 (n : ℕ) : (divSet3 n).card = tauOdd (n + 1) := by
  rw [tauOdd_def]; apply Finset.card_image_of_injOn
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, mem_oddDivisors_iff] at hm₁ hm₂
  obtain ⟨k₁, rfl⟩ := hm₁.2.1; obtain ⟨k₂, rfl⟩ := hm₂.2.1
  dsimp at heq; omega

/-- Lower bound `τ(n) ≤ a_n` for `n ≥ 1`. -/
theorem tau_le_aSeq {n : ℕ} (hn : 1 ≤ n) : n.divisors.card ≤ aSeq n := by
  rw [← card_divSet1 hn]; exact Finset.card_le_card (divSet1_subset hn)

/-- Lower bound `τ(2n - 1) ≤ a_n` for `n ≥ 1`. -/
theorem tau_two_mul_sub_one_le_aSeq {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1).divisors.card ≤ aSeq n := by
  rw [← card_divSet2 hn]; exact Finset.card_le_card (divSet2_subset hn)

/-- Lower bound `τ_o(n + 1) ≤ a_n` for `n ≥ 1`. -/
theorem tauOdd_succ_le_aSeq {n : ℕ} (hn : 1 ≤ n) : tauOdd (n + 1) ≤ aSeq n := by
  rw [← card_divSet3 n]; exact Finset.card_le_card (divSet3_subset hn)

/-- Maximum lower bound `max {τ(n), τ(2n - 1), τ_o(n + 1)} ≤ a_n` for `n ≥ 1`. -/
theorem max_tau_le_aSeq {n : ℕ} (hn : 1 ≤ n) :
    max (max n.divisors.card (2 * n - 1).divisors.card) (tauOdd (n + 1)) ≤ aSeq n :=
  max_le (max_le (tau_le_aSeq hn) (tau_two_mul_sub_one_le_aSeq hn)) (tauOdd_succ_le_aSeq hn)

private lemma mem_divSet1_iff {n x : ℕ} (hn : 1 ≤ n) :
    x ∈ divSet1 n ↔ x < n ∧ (n - x) ∣ n := by
  rw [divSet1, Finset.mem_image]; constructor
  · rintro ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hn
    have hd_le : d ≤ n := Nat.le_of_dvd hn hd.1
    rw [show n - (n - d) = d by omega]
    exact ⟨by omega, hd.1⟩
  · rintro ⟨hx, hdvd⟩
    refine ⟨n - x, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, by omega⟩

private lemma mem_divSet2_iff {n x : ℕ} (hn : 1 ≤ n) :
    x ∈ divSet2 n ↔ (2 * x + 1) ∣ (2 * n - 1) := by
  rw [divSet2, Finset.mem_image]; constructor
  · rintro ⟨m, hm, rfl⟩
    rw [Nat.mem_divisors] at hm
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]; by_contra hne
      have : 2 ∣ 2 * n - 1 := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm.1; omega
    obtain ⟨k, rfl⟩ := hm_odd
    rw [show 2 * ((2 * k + 1 - 1) / 2) + 1 = 2 * k + 1 by omega]
    exact hm.1
  · intro hdvd
    refine ⟨2 * x + 1, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, by omega⟩

private lemma mem_divSet3_iff {n x : ℕ} :
    x ∈ divSet3 n ↔ (2 * x + 1) ∣ (n + 1) := by
  rw [divSet3, Finset.mem_image]; constructor
  · rintro ⟨m, hm, rfl⟩
    rw [mem_oddDivisors_iff] at hm
    obtain ⟨k, rfl⟩ := hm.2.1
    rw [show 2 * ((2 * k + 1 - 1) / 2) + 1 = 2 * k + 1 by omega]
    exact hm.1
  · intro hdvd
    refine ⟨2 * x + 1, mem_oddDivisors_iff.mpr ⟨hdvd, ⟨x, rfl⟩, by omega⟩, by omega⟩

private lemma divSet1_inter_divSet2_subset {n : ℕ} (hn : 1 ≤ n) :
    divSet1 n ∩ divSet2 n ⊆ {0, n - 1} := by
  intro x hx
  rw [Finset.mem_inter, mem_divSet1_iff hn, mem_divSet2_iff hn] at hx
  rcases hx with ⟨⟨hx_lt, hd1⟩, hd2⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · exact Or.inl rfl
  · right
    obtain ⟨q, hq⟩ := hd1
    have hq_ge : 2 ≤ q := by
      rcases q with _ | _ | q <;> omega
    have h2n : 2 * n - 1 = 2 * x + 1 + 2 * (n - x - 1) := by omega
    have hdvd_twice : (2 * x + 1) ∣ 2 * (n - x - 1) := by
      have : 2 * (n - x - 1) = (2 * n - 1) - (2 * x + 1) := by omega
      rw [this]
      exact Nat.dvd_sub hd2 (dvd_refl _)
    have hcop : Nat.Coprime (2 * x + 1) 2 := by
      rw [Nat.coprime_two_right]; exact ⟨x, rfl⟩
    have hdvd_sub : (2 * x + 1) ∣ (n - x - 1) := hcop.dvd_of_dvd_mul_left hdvd_twice
    by_contra hne
    have hpos_sub : 0 < n - x - 1 := by omega
    have hle := Nat.le_of_dvd hpos_sub hdvd_sub
    have h2nx : (n - x) * 2 ≤ n := (Nat.mul_le_mul_left (n - x) hq_ge).trans hq.symm.le
    omega

private lemma divSet1_inter_divSet3_subset {n : ℕ} (hn : 1 ≤ n) :
    divSet1 n ∩ divSet3 n ⊆ {0} ∪ (if 2 ∣ n then {n / 2} else ∅) := by
  intro x hx
  rw [Finset.mem_inter, mem_divSet1_iff hn, mem_divSet3_iff] at hx
  rcases hx with ⟨⟨hx_lt, hd1⟩, hd3⟩
  rw [Finset.mem_union, Finset.mem_singleton]
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · exact Or.inl rfl
  · right
    obtain ⟨q, hq⟩ := hd1
    have hq_ge : 2 ≤ q := by rcases q with _ | _ | q <;> omega
    have h2nx : (n - x) * 2 ≤ n := (Nat.mul_le_mul_left (n - x) hq_ge).trans hq.symm.le
    have hle2 : 2 * x + 1 ≤ n + 1 := Nat.le_of_dvd (by omega) hd3
    have h2x : 2 * x = n := by omega
    have h2dvd : 2 ∣ n := ⟨x, h2x.symm⟩
    simp [h2dvd]; omega

private lemma divSet2_inter_divSet3_subset {n : ℕ} (hn : 1 ≤ n) :
    divSet2 n ∩ divSet3 n ⊆ {0} ∪ (if 3 ∣ n + 1 then {1} else ∅) := by
  intro x hx
  rw [Finset.mem_inter, mem_divSet2_iff hn, mem_divSet3_iff] at hx
  rcases hx with ⟨hd2, hd3⟩
  have hdvd3 : (2 * x + 1) ∣ 3 := by
    have : 3 = 2 * (n + 1) - (2 * n - 1) := by omega
    rw [this]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd3 2) hd2
  have hle3 : 2 * x + 1 ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
  rw [Finset.mem_union, Finset.mem_singleton]
  rcases x with _ | _ | x
  · exact Or.inl rfl
  · right
    have h3 : 3 ∣ n + 1 := by simpa using hd3
    simp [h3]
  · omega

/-- Inclusion-exclusion lower bound on `a_n` (Theorem `\label{disug}`):
`τ(n) + τ(2n - 1) + τ_o(n + 1) ≤ a_n + 3 + δ_{2 ∣ n} + δ_{3 ∣ n + 1}` for every `n ≥ 1`. -/
theorem aSeq_ge_sum_tau_sub {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card + (2 * n - 1).divisors.card + tauOdd (n + 1) ≤
      aSeq n + 3 + (if 2 ∣ n then 1 else 0) + (if 3 ∣ n + 1 then 1 else 0) := by
  let A := divSet1 n; let B := divSet2 n; let C := divSet3 n
  have hU_sub : A ∪ B ∪ C ⊆ sdivFilter n :=
    Finset.union_subset (Finset.union_subset (divSet1_subset hn) (divSet2_subset hn))
      (divSet3_subset hn)
  have hU_le : (A ∪ B ∪ C).card ≤ aSeq n := Finset.card_le_card hU_sub
  have hAB := Finset.card_union_add_card_inter A B
  have hABC := Finset.card_union_add_card_inter (A ∪ B) C
  have hinter_sub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x hx; rw [Finset.mem_inter, Finset.mem_union] at hx
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]; tauto
  have hc12 : (A ∩ B).card ≤ 2 :=
    (Finset.card_le_card (divSet1_inter_divSet2_subset hn)).trans (Finset.card_insert_le _ _)
  have hA : A.card = n.divisors.card := card_divSet1 hn
  have hB : B.card = (2 * n - 1).divisors.card := card_divSet2 hn
  have hC : C.card = tauOdd (n + 1) := card_divSet3 n
  have hdisj13 : ((A ∩ C) \ {0}).card ≤ (if 2 ∣ n then 1 else 0) := by
    have hsub : (A ∩ C) \ {0} ⊆ if 2 ∣ n then {n / 2} else ∅ := by
      intro x hx; rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      have := divSet1_inter_divSet3_subset hn hx.1
      rw [Finset.mem_union, Finset.mem_singleton] at this
      exact this.resolve_left hx.2
    refine (Finset.card_le_card hsub).trans ?_
    split_ifs <;> simp
  have hdisj23 : ((B ∩ C) \ {0}).card ≤ (if 3 ∣ n + 1 then 1 else 0) := by
    have hsub : (B ∩ C) \ {0} ⊆ if 3 ∣ n + 1 then {1} else ∅ := by
      intro x hx; rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      have := divSet2_inter_divSet3_subset hn hx.1
      rw [Finset.mem_union, Finset.mem_singleton] at this
      exact this.resolve_left hx.2
    refine (Finset.card_le_card hsub).trans ?_
    split_ifs <;> simp
  have hsub_u : (A ∪ B) ∩ C ⊆ {0} ∪ (((A ∩ C) \ {0}) ∪ ((B ∩ C) \ {0})) := by
    intro x hx; by_cases hx0 : x = 0
    · simp [hx0]
    · have := hinter_sub hx
      simp only [Finset.singleton_union, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_inter, Finset.mem_singleton] at this ⊢
      tauto
  have hcard_u : ((A ∪ B) ∩ C).card ≤
      1 + (if 2 ∣ n then 1 else 0) + (if 3 ∣ n + 1 then 1 else 0) := by
    refine (Finset.card_le_card hsub_u).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
    have h2 := (Finset.card_union_le ((A ∩ C) \ {0}) ((B ∩ C) \ {0})).trans
      (Nat.add_le_add hdisj13 hdisj23)
    omega
  omega

/-- Integer form of the inclusion-exclusion lower bound on `a_n`. -/
theorem aSeq_ge_sum_tau_sub_int {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℤ) + ((2 * n - 1).divisors.card : ℤ) + (tauOdd (n + 1) : ℤ) - 3 -
        (if 2 ∣ n then (1 : ℤ) else 0) - (if 3 ∣ n + 1 then (1 : ℤ) else 0) ≤
      (aSeq n : ℤ) := by
  have h := aSeq_ge_sum_tau_sub hn
  split_ifs at h ⊢ <;> omega

end Papers.arxiv_2102_02739
