module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2107_13538.HammingSpectrum

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Lee Distance Spectrum and Minimal Lee Distance of Maiorana–McFarland Gbent Functions

This module formalizes Subsection 4.2 (*Lee distance spectrum*) of Section 4
(``) of arXiv:2107.13538v1, together with the
sharp repaired statements and counterexamples for its minimal Lee distance proposition and
generalized Reed–Muller comparison corollary:

1. **Generalized Lee distance spectrum (Subsection 4.2 Theorem)**:
   For any even $q \ge 2$ and $k \ge 1$, the Lee distance between $f_1 = \frac{q}{2} h_1 + d_1$
   and $f_2 = \frac{q}{2} h_2 + d_2$ equals $(2^{2k} - d) w + d (q/2 - w)$ where
   $w = \mathrm{wt}_L(d_1 - d_2)$ and $d = \mathrm{dist}_H(h_1, h_2)$, yielding the exact Lee
   distance spectrum
   $$\{q \cdot 2^{2k - 2}\} \cup \bigcup_{w = 0}^{q / 2} \bigcup_{r = 0}^{k - 1}
   \bigl\{q \cdot 2^{2k - 2} + q \cdot 2^{2k - 2 - r} - w \cdot 2^{2k - r},\;
   q \cdot 2^{2k - 2} - q \cdot 2^{2k - 2 - r} + w \cdot 2^{2k - r}\bigr\},$$
   with every distance attained.
2. **Minimal Lee distance (Subsection 4.2 Proposition — statement discrepancy repaired)**:
   - For $q > 8$ (e.g. $q = 10, n = 4$), the $r = 0$ constant-shift pair $f_1(x, y) =
     5\langle x, y \rangle$ and $f_2(x, y) = 5\langle x, y \rangle + 1$ satisfies
     $\mathrm{dist}_L(f_1, f_2) = 16 < 20 = 10 \cdot 2^{4 - 3}$
     (`counterexample_min_leeDist_q10_n4`).
   - For all $k \ge 2$ ($n = 2k \ge 4$) and even $q \ge 2$, the exact minimal nonzero Lee distance
     on $\mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(2k)$ is
     $\min(q \cdot 2^{2k - 3}, 2^{2k})$ (`leeDist_ge_min_gen_mm`, `exists_leeDist_eq_min_gen_mm`),
     which equals $q \cdot 2^{2k - 3}$ whenever $q \le 8$.
3. **Generalized Reed–Muller comparison (Subsection 4.2 Corollary — statement discrepancy
   repaired)**:
   - Hamming distance $2^{n - 2}$ is attained on $\mathrm{SB}_{\mathcal{GM}^q}^+(n)$ for every
     even $q \ge 2$ (`counterexample_corollary_hamming_q4_n4` at $q = 4, n = 4$).
   - By contrast, the generalized Reed–Muller quadratic minimal **Lee** distance $2^{2k - 2}$ is
     attained between distinct elements of $\mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup
     \mathrm{SB}_{\mathcal{GM}^q}^-(2k)$ ($k \ge 2$) if and only if $q = 2$
     (`exists_distinct_leeDist_eq_two_pow_sub_two_iff`).

## Main declarations

- `Papers.arxiv_2107_13538.leeDist_bool_lift`: Lee distance formula for lifted Boolean functions.
- `Papers.arxiv_2107_13538.leeSpectrumSet`, `Papers.arxiv_2107_13538.leeSpectrum`: Lee distance
  spectrum set and pairwise Lee spectrum functional.
- `Papers.arxiv_2107_13538.leeSpectrum_gen_mm`: Subsection 4.2 Theorem.
- `Papers.arxiv_2107_13538.counterexample_min_leeDist_q10_n4`,
  `Papers.arxiv_2107_13538.leeDist_ge_min_gen_mm`,
  `Papers.arxiv_2107_13538.exists_leeDist_eq_min_gen_mm`: counterexample and sharp repaired
  Subsection 4.2 Proposition.
- `Papers.arxiv_2107_13538.counterexample_corollary_hamming_q4_n4`,
  `Papers.arxiv_2107_13538.exists_distinct_leeDist_eq_two_pow_sub_two_iff`: counterexample and
  sharp repaired Subsection 4.2 Corollary.

## Source correspondence

Section 4 (``), Subsection 4.2 (lines 412–515)
of Aleksandr Kutsenko, *On constructions and properties of self-dual generalized bent functions*
(`arXiv:2107.13538v1`).

## Formalization Notes

See `README.md#formalization-notes` for the two statement discrepancies in Subsection 4.2
Proposition (lines 456–458) and Subsection 4.2 Corollary (lines 512–514).
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix

/-! ### Generalized Lee Distance Spectrum (Subsection 4.2 Theorem) -/

/-- Exact Lee distance formula between two lifted Boolean functions
$f_1 = \frac{q}{2} h_1 + d_1$ and $f_2 = \frac{q}{2} h_2 + d_2$:
$$\mathrm{dist}_L(f_1, f_2) = (2^n - d) w + d (q / 2 - w),$$
where $d = \mathrm{dist}_H(h_1, h_2)$ and $w = \mathrm{wt}_L(d_1 - d_2)$. -/
theorem leeDist_bool_lift {n q : ℕ} [NeZero q] (heven : Even q)
    (h₁ h₂ : GenBoolFun n 2) (d₁ d₂ : ZMod q) :
    leeDist
      (fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₁ z).val : ZMod q) + d₁)
      (fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₂ z).val : ZMod q) + d₂) =
      (2 ^ n - hammingDist h₁ h₂) * leeWeight (d₁ - d₂) +
        hammingDist h₁ h₂ * (q / 2 - leeWeight (d₁ - d₂)) := by
  classical
  rw [leeDist_def]
  have hhalf_2 := half_zmod_add_self heven
  have hpt : ∀ z : Fin n → ZMod 2,
      leeWeight ((((q / 2 : ℕ) : ZMod q) * ((h₁ z).val : ZMod q) + d₁) -
        (((q / 2 : ℕ) : ZMod q) * ((h₂ z).val : ZMod q) + d₂)) =
      if h₁ z ≠ h₂ z then q / 2 - leeWeight (d₁ - d₂) else leeWeight (d₁ - d₂) := by
    intro z
    rcases zmod2_eq_zero_or_one (h₁ z) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (h₂ z) with hb | hb
    · rw [ha, hb]
      simp only [ne_self_iff_false, ↓reduceIte, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add]
    · rw [ha, hb]
      simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        zero_add]
      have h1 : d₁ - (((q / 2 : ℕ) : ZMod q) + d₂) = (d₁ - d₂) + ((q / 2 : ℕ) : ZMod q) := by
        have hneg : -((q / 2 : ℕ) : ZMod q) = ((q / 2 : ℕ) : ZMod q) :=
          neg_eq_of_add_eq_zero_right hhalf_2
        calc
          d₁ - (((q / 2 : ℕ) : ZMod q) + d₂) = (d₁ - d₂) + (-((q / 2 : ℕ) : ZMod q)) := by ring
          _ = (d₁ - d₂) + ((q / 2 : ℕ) : ZMod q) := by rw [hneg]
      rw [h1, leeWeight_add_half heven]
      simp [show (0 : ZMod 2) ≠ 1 by decide]
    · rw [ha, hb]
      simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
        zero_add]
      have h1 : ((q / 2 : ℕ) : ZMod q) + d₁ - d₂ = (d₁ - d₂) + ((q / 2 : ℕ) : ZMod q) := by ring
      rw [h1, leeWeight_add_half heven]
      simp [show (1 : ZMod 2) ≠ 0 by decide]
    · rw [ha, hb]
      simp only [ne_self_iff_false, ↓reduceIte]
      have h1 : (((q / 2 : ℕ) : ZMod q) * ((1 : ZMod 2).val : ZMod q) + d₁) -
          (((q / 2 : ℕ) : ZMod q) * ((1 : ZMod 2).val : ZMod q) + d₂) = d₁ - d₂ := by ring
      rw [h1]
  simp_rw [hpt]
  let S_ne := Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ h₁ z ≠ h₂ z)
  let S_eq := Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ ¬ (h₁ z ≠ h₂ z))
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin n → ZMod 2 ↦ h₁ z ≠ h₂ z)
    (fun z ↦ if h₁ z ≠ h₂ z then q / 2 - leeWeight (d₁ - d₂) else leeWeight (d₁ - d₂))).symm
  rw [hsplit]
  have h1 : (∑ z ∈ S_ne,
      if h₁ z ≠ h₂ z then q / 2 - leeWeight (d₁ - d₂) else leeWeight (d₁ - d₂)) =
      hammingDist h₁ h₂ * (q / 2 - leeWeight (d₁ - d₂)) := by
    have hcongr : ∀ z ∈ S_ne,
        (if h₁ z ≠ h₂ z then q / 2 - leeWeight (d₁ - d₂) else leeWeight (d₁ - d₂)) =
          q / 2 - leeWeight (d₁ - d₂) := by
      intro z hz
      simp [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    rfl
  have h2 : (∑ z ∈ S_eq,
      if h₁ z ≠ h₂ z then q / 2 - leeWeight (d₁ - d₂) else leeWeight (d₁ - d₂)) =
      (2 ^ n - hammingDist h₁ h₂) * leeWeight (d₁ - d₂) := by
    have hcongr : ∀ z ∈ S_eq,
        (if h₁ z ≠ h₂ z then q / 2 - leeWeight (d₁ - d₂) else leeWeight (d₁ - d₂)) =
          leeWeight (d₁ - d₂) := by
      intro z hz
      simp [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have hcards : S_ne.card + S_eq.card = (Finset.univ : Finset (Fin n → ZMod 2)).card :=
      Finset.card_filter_add_card_filter_not _
    have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [Fintype.card_pi]
    rw [huniv] at hcards
    have hcard_eq : S_eq.card = 2 ^ n - hammingDist h₁ h₂ := by
      change S_ne.card + S_eq.card = 2 ^ n at hcards
      change S_eq.card = 2 ^ n - S_ne.card
      omega
    rw [hcard_eq]
  rw [h1, h2, add_comm]

/-- The Lee distance spectrum set in $2k$ variables over $\mathbb{Z}_q$:
$$\{q \cdot 2^{2k - 2}\} \cup \bigcup_{w = 0}^{q / 2} \bigcup_{r = 0}^{k - 1}
\bigl\{q \cdot 2^{2k - 2} + q \cdot 2^{2k - 2 - r} - w \cdot 2^{2k - r},\;
q \cdot 2^{2k - 2} - q \cdot 2^{2k - 2 - r} + w \cdot 2^{2k - r}\bigr\}.$$ -/
def leeSpectrumSet (k q : ℕ) : Set ℕ :=
  {q * 2 ^ (2 * k - 2)} ∪
    ⋃ w ∈ Finset.range (q / 2 + 1),
      ⋃ r ∈ Finset.range k,
        ({q * 2 ^ (2 * k - 2) + q * 2 ^ (2 * k - 2 - r) - w * 2 ^ (2 * k - r),
          q * 2 ^ (2 * k - 2) - q * 2 ^ (2 * k - 2 - r) + w * 2 ^ (2 * k - r)} : Set ℕ)

/-- The set of all pairwise Lee distances $\mathrm{Sp}_L(S) = \{\mathrm{dist}_L(f_1, f_2)
\mid f_1, f_2 \in S\}$ on a subset $S \subseteq \mathcal{GF}_n^q$. -/
def leeSpectrum {n q : ℕ} (S : Set (GenBoolFun n q)) : Set ℕ :=
  {D | ∃ f₁ ∈ S, ∃ f₂ ∈ S, leeDist f₁ f₂ = D}

/-- **Subsection 4.2 Theorem**: For every $k \ge 1$ and even $q \ge 2$, the Lee distance spectrum
of generalized (anti-)self-dual Maiorana–McFarland bent functions is `leeSpectrumSet k q`, and
every listed distance is attained:
$$\mathrm{Sp}_L\bigl(\mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup
\mathrm{SB}_{\mathcal{GM}^q}^-(2k)\bigr) = \mathrm{leeSpectrumSet}\,k\,q.$$ -/
theorem leeSpectrum_gen_mm {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq2 : 2 ≤ q) (heven : Even q) :
    leeSpectrum (selfDualMMSet k q ∪ antiSelfDualMMSet k q) = leeSpectrumSet k q := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have heven' : Even (m + m) := ⟨m, rfl⟩
  have h2k_eq : k + k = 2 * k := by ring
  have hpow_n : 2 ^ (k + k) = 4 * 2 ^ (2 * k - 2) := by
    have h2k : k + k = (2 * k - 2) + 2 := by omega
    rw [h2k, pow_add]; ring
  have hpow_1 : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    have h : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [h, pow_succ]; ring
  have halg_mid : ∀ w ≤ m,
      (2 ^ (k + k) - 2 ^ (2 * k - 1)) * w + 2 ^ (2 * k - 1) * (m - w) =
        (m + m) * 2 ^ (2 * k - 2) := by
    intro w hw
    rw [hpow_n, hpow_1]
    have hsub : 4 * 2 ^ (2 * k - 2) - 2 * 2 ^ (2 * k - 2) = 2 * 2 ^ (2 * k - 2) := by omega
    rw [hsub]
    zify [hw]
    ring
  have halg_plus : ∀ (w : ℕ) (_ : w ≤ m) (r : ℕ) (_ : r < k),
      (2 ^ (k + k) - (2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - r))) * w +
        (2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - r)) * (m - w) =
      (m + m) * 2 ^ (2 * k - 2) + (m + m) * 2 ^ (2 * k - 2 - r) - w * 2 ^ (2 * k - r) := by
    intro w hw r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_zero]
      rw [hpow_n, hpow_1]
      have h1 : 4 * 2 ^ (2 * k - 2) - (2 * 2 ^ (2 * k - 2) + 2 * 2 ^ (2 * k - 2)) = 0 := by omega
      have h2 : 2 ^ (2 * k) = 4 * 2 ^ (2 * k - 2) := by
        conv_lhs => rw [← h2k_eq]; exact hpow_n
      rw [h1, zero_mul, zero_add, h2]
      have hle : w * (4 * 2 ^ (2 * k - 2)) ≤
          (m + m) * 2 ^ (2 * k - 2) + (m + m) * 2 ^ (2 * k - 2) := by
        have : w * 4 ≤ (m + m) + (m + m) := by omega
        nlinarith [Nat.zero_le (2 ^ (2 * k - 2))]
      zify [hw, hle]
      ring
    · have hr1 : 1 ≤ r := by omega
      have hp1 : 2 ^ (2 * k - 1 - r) = 2 * 2 ^ (2 * k - 2 - r) := by
        have h : 2 * k - 1 - r = (2 * k - 2 - r) + 1 := by omega
        rw [h, pow_succ]; ring
      have hp2 : 2 ^ (2 * k - r) = 4 * 2 ^ (2 * k - 2 - r) := by
        have h : 2 * k - r = (2 * k - 2 - r) + 2 := by omega
        rw [h, pow_add]; ring
      have hp3 : 2 ^ (2 * k - 2) = 2 ^ r * 2 ^ (2 * k - 2 - r) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_n, hpow_1, hp1, hp2, hp3]
      have h2r : 2 ≤ 2 ^ r := by
        have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
        simpa using this
      have hle1 : 2 * (2 ^ r * 2 ^ (2 * k - 2 - r)) + 2 * 2 ^ (2 * k - 2 - r) ≤
          4 * (2 ^ r * 2 ^ (2 * k - 2 - r)) := by
        nlinarith [Nat.zero_le (2 ^ (2 * k - 2 - r))]
      have hle2 : w * (4 * 2 ^ (2 * k - 2 - r)) ≤
          (m + m) * (2 ^ r * 2 ^ (2 * k - 2 - r)) + (m + m) * 2 ^ (2 * k - 2 - r) := by
        have : 4 * w ≤ (m + m) * 2 ^ r + (m + m) := by nlinarith
        nlinarith [Nat.zero_le (2 ^ (2 * k - 2 - r))]
      zify [hw, hle1, hle2]
      ring
  have halg_minus : ∀ (w : ℕ) (_ : w ≤ m) (r : ℕ) (_ : r < k),
      (2 ^ (k + k) - (2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - r))) * w +
        (2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - r)) * (m - w) =
      (m + m) * 2 ^ (2 * k - 2) - (m + m) * 2 ^ (2 * k - 2 - r) + w * 2 ^ (2 * k - r) := by
    intro w hw r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_self, zero_mul, add_zero, tsub_zero]
      rw [h2k_eq]
      ring
    · have hr1 : 1 ≤ r := by omega
      have hp1 : 2 ^ (2 * k - 1 - r) = 2 * 2 ^ (2 * k - 2 - r) := by
        have h : 2 * k - 1 - r = (2 * k - 2 - r) + 1 := by omega
        rw [h, pow_succ]; ring
      have hp2 : 2 ^ (2 * k - r) = 4 * 2 ^ (2 * k - 2 - r) := by
        have h : 2 * k - r = (2 * k - 2 - r) + 2 := by omega
        rw [h, pow_add]; ring
      have hp3 : 2 ^ (2 * k - 2) = 2 ^ r * 2 ^ (2 * k - 2 - r) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_n, hpow_1, hp1, hp2, hp3]
      have h2r : 2 ≤ 2 ^ r := by
        have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
        simpa using this
      have hle1 : 2 * 2 ^ (2 * k - 2 - r) ≤ 2 * (2 ^ r * 2 ^ (2 * k - 2 - r)) := by
        nlinarith [Nat.zero_le (2 ^ (2 * k - 2 - r))]
      have hle2 : 2 * (2 ^ r * 2 ^ (2 * k - 2 - r)) - 2 * 2 ^ (2 * k - 2 - r) ≤
          4 * (2 ^ r * 2 ^ (2 * k - 2 - r)) := by omega
      have hle3 : (m + m) * 2 ^ (2 * k - 2 - r) ≤
          (m + m) * (2 ^ r * 2 ^ (2 * k - 2 - r)) := by
        nlinarith [Nat.zero_le (2 ^ (2 * k - 2 - r))]
      zify [hw, hle1, hle2, hle3]
      ring
  ext D
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have hlift1 : ∃ h₁ ∈ selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2, ∃ d₁ : ZMod (m + m),
        f₁ = fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((h₁ z).val : ZMod (m + m)) + d₁ := by
      rcases hf₁ with hf₁ | hf₁
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven').1.mp hf₁ with ⟨h₁, hh₁, d₁, rfl⟩
        exact ⟨h₁, Or.inl hh₁, d₁, rfl⟩
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven').2.mp hf₁ with ⟨h₁, hh₁, d₁, rfl⟩
        exact ⟨h₁, Or.inr hh₁, d₁, rfl⟩
    have hlift2 : ∃ h₂ ∈ selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2, ∃ d₂ : ZMod (m + m),
        f₂ = fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((h₂ z).val : ZMod (m + m)) + d₂ := by
      rcases hf₂ with hf₂ | hf₂
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven').1.mp hf₂ with ⟨h₂, hh₂, d₂, rfl⟩
        exact ⟨h₂, Or.inl hh₂, d₂, rfl⟩
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven').2.mp hf₂ with ⟨h₂, hh₂, d₂, rfl⟩
        exact ⟨h₂, Or.inr hh₂, d₂, rfl⟩
    rcases hlift1 with ⟨h₁, hh₁, d₁, rfl⟩
    rcases hlift2 with ⟨h₂, hh₂, d₂, rfl⟩
    rw [leeDist_bool_lift heven', hdiv]
    set w := leeWeight (d₁ - d₂)
    have hw : w ≤ m := by
      have := leeWeight_le_half (d₁ - d₂)
      omega
    have hd_mem : hammingDist h₁ h₂ ∈ hammingSpectrumSet k := by
      rw [← hammingSpectrum_bool_mm hk]
      exact ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    rcases hd_mem with hd_mid | hd_union
    · rw [Set.mem_singleton_iff] at hd_mid
      rw [hd_mid, halg_mid w hw]
      left; rfl
    · rw [Set.mem_iUnion₂] at hd_union
      rcases hd_union with ⟨r, hr, hcases⟩
      have hr' : r < k := Finset.mem_range.mp hr
      right
      rw [Set.mem_iUnion₂]
      refine ⟨w, Finset.mem_range.mpr (by rw [hdiv]; omega), ?_⟩
      rw [Set.mem_iUnion₂]
      refine ⟨r, hr, ?_⟩
      rcases hcases with hd_p | hd_m
      · rw [hd_p, halg_plus w hw r hr']
        left; rfl
      · rw [Set.mem_singleton_iff] at hd_m
        rw [hd_m, halg_minus w hw r hr']
        right; rfl
  · intro hD
    rcases hD with hD_mid | hD_union
    · rw [Set.mem_singleton_iff] at hD_mid
      subst hD_mid
      have hd_mid : 2 ^ (2 * k - 1) ∈
          hammingSpectrum (selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2) := by
        rw [hammingSpectrum_bool_mm hk]; left; rfl
      rcases hd_mid with ⟨h₁, hh₁, h₂, hh₂, hd_eq⟩
      let f₁ : GenBoolFun (k + k) (m + m) :=
        fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((h₁ z).val : ZMod (m + m)) + 0
      let f₂ : GenBoolFun (k + k) (m + m) :=
        fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((h₂ z).val : ZMod (m + m)) + 0
      have hf₁ : f₁ ∈ selfDualMMSet k (m + m) ∪ antiSelfDualMMSet k (m + m) := by
        rcases hh₁ with hh₁ | hh₁
        · left; exact (mem_genMM_iff_exists_bool_lift hq2 heven').1.mpr ⟨h₁, hh₁, 0, rfl⟩
        · right; exact (mem_genMM_iff_exists_bool_lift hq2 heven').2.mpr ⟨h₁, hh₁, 0, rfl⟩
      have hf₂ : f₂ ∈ selfDualMMSet k (m + m) ∪ antiSelfDualMMSet k (m + m) := by
        rcases hh₂ with hh₂ | hh₂
        · left; exact (mem_genMM_iff_exists_bool_lift hq2 heven').1.mpr ⟨h₂, hh₂, 0, rfl⟩
        · right; exact (mem_genMM_iff_exists_bool_lift hq2 heven').2.mpr ⟨h₂, hh₂, 0, rfl⟩
      refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
      rw [leeDist_bool_lift heven', hd_eq, sub_self, leeWeight_zero, hdiv]
      exact halg_mid 0 (by omega)
    · rw [Set.mem_iUnion₂] at hD_union
      rcases hD_union with ⟨w, hw_mem, hD_r⟩
      rw [hdiv, Finset.mem_range] at hw_mem
      have hw : w ≤ m := by omega
      rw [Set.mem_iUnion₂] at hD_r
      rcases hD_r with ⟨r, hr, hcases⟩
      have hr' : r < k := Finset.mem_range.mp hr
      let d₁ : ZMod (m + m) := (w : ZMod (m + m))
      have hw_val : leeWeight (d₁ - 0) = w := by
        rw [sub_zero, leeWeight_def]
        have hlt : w < m + m := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        omega
      rcases exists_selfDualMM_bool_hammingDist hr' with
        ⟨⟨hsub₁, hhsub₁, hsub₂, hhsub₂, hd_sub⟩, ⟨hadd₁, hhadd₁, hadd₂, hhadd₂, hd_add⟩⟩
      rcases hcases with rfl | hD_eq
      · let f₁ : GenBoolFun (k + k) (m + m) :=
          fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((hadd₁ z).val : ZMod (m + m)) + d₁
        let f₂ : GenBoolFun (k + k) (m + m) :=
          fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((hadd₂ z).val : ZMod (m + m)) + 0
        have hf₁ : f₁ ∈ selfDualMMSet k (m + m) ∪ antiSelfDualMMSet k (m + m) :=
          Or.inl ((mem_genMM_iff_exists_bool_lift hq2 heven').1.mpr ⟨hadd₁, hhadd₁, d₁, rfl⟩)
        have hf₂ : f₂ ∈ selfDualMMSet k (m + m) ∪ antiSelfDualMMSet k (m + m) :=
          Or.inl ((mem_genMM_iff_exists_bool_lift hq2 heven').1.mpr ⟨hadd₂, hhadd₂, 0, rfl⟩)
        refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
        rw [leeDist_bool_lift heven', hd_add, hw_val, hdiv, halg_plus w hw r hr']
      · rw [Set.mem_singleton_iff] at hD_eq
        subst hD_eq
        let f₁ : GenBoolFun (k + k) (m + m) :=
          fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((hsub₁ z).val : ZMod (m + m)) + d₁
        let f₂ : GenBoolFun (k + k) (m + m) :=
          fun z ↦ (((m + m) / 2 : ℕ) : ZMod (m + m)) * ((hsub₂ z).val : ZMod (m + m)) + 0
        have hf₁ : f₁ ∈ selfDualMMSet k (m + m) ∪ antiSelfDualMMSet k (m + m) :=
          Or.inl ((mem_genMM_iff_exists_bool_lift hq2 heven').1.mpr ⟨hsub₁, hhsub₁, d₁, rfl⟩)
        have hf₂ : f₂ ∈ selfDualMMSet k (m + m) ∪ antiSelfDualMMSet k (m + m) :=
          Or.inl ((mem_genMM_iff_exists_bool_lift hq2 heven').1.mpr ⟨hsub₂, hhsub₂, 0, rfl⟩)
        refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
        rw [leeDist_bool_lift heven', hd_sub, hw_val, hdiv, halg_minus w hw r hr']

/-! ### Sharp Repaired Minimal Lee Distance & Discrepancy Counterexamples -/

/-- **Counterexample to Subsection 4.2 Proposition (lines 456–458 of `arXiv:2107.13538v1`)**:
At $q = 10$ (positive even) and $n = 4$ ($k = 2$), the two distinct self-dual generalized
Maiorana–McFarland bent functions $f_1(x, y) = 5\langle x, y \rangle$ and
$f_2(x, y) = 5\langle x, y \rangle + 1$ in $\mathrm{SB}_{\mathcal{GM}^{10}}^+(4)$ satisfy
$\mathrm{dist}_L(f_1, f_2) = 16 < 20 = 10 \cdot 2^{4 - 3}$. -/
theorem counterexample_min_leeDist_q10_n4 :
    ∃ (f₁ f₂ : GenBoolFun (2 + 2) 10),
      f₁ ∈ selfDualMMSet 2 10 ∧
      f₂ ∈ selfDualMMSet 2 10 ∧
      f₁ ≠ f₂ ∧
      leeDist f₁ f₂ = 16 ∧
      leeDist f₁ f₂ < 10 * 2 ^ (4 - 3) := by
  let L : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  have hL : L ∈ Matrix.orthogonalGroup (Fin 2) (ZMod 2) := Submonoid.one_mem _
  have hb0 : Even (hammingNorm (0 : Fin 2 → ZMod 2)) := by simp
  let f₁ : GenBoolFun (2 + 2) 10 := genMMParamFun L 0 0
  let f₂ : GenBoolFun (2 + 2) 10 := genMMParamFun L 0 1
  have hf₁ : f₁ ∈ selfDualMMSet 2 10 :=
    (mem_selfDualMMSet_iff (by norm_num : 2 ≤ 10) ⟨5, rfl⟩).mpr ⟨L, hL, 0, hb0, 0, rfl⟩
  have hf₂ : f₂ ∈ selfDualMMSet 2 10 :=
    (mem_selfDualMMSet_iff (by norm_num : 2 ≤ 10) ⟨5, rfl⟩).mpr ⟨L, hL, 0, hb0, 1, rfl⟩
  have hne : f₁ ≠ f₂ := by
    intro h
    have h0 := congrFun h 0
    simp only [f₁, f₂, genMMParamFun_def, add_zero] at h0
    exact absurd h0 (by decide)
  have hdist : leeDist f₁ f₂ = 16 := by
    rw [leeDist_def]
    have hpt : ∀ z : Fin (2 + 2) → ZMod 2, leeWeight (f₁ z - f₂ z) = 1 := by
      intro z
      have hdiff : f₁ z - f₂ z = -1 := by
        simp only [f₁, f₂, genMMParamFun_def]
        ring
      rw [hdiff, leeWeight_neg]
      decide
    simp_rw [hpt]
    simp [Fintype.card_pi]
  exact ⟨f₁, f₂, hf₁, hf₂, hne, hdist, by rw [hdist]; norm_num⟩

/-- **Sharp Repaired Subsection 4.2 Proposition (lower bound)**:
For every $k \ge 2$ (so $n = 2k \ge 4$ even), even $q \ge 2$, and distinct
$f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(2k)$,
$$\min(q \cdot 2^{2k - 3},\; 2^{2k}) \le \mathrm{dist}_L(f_1, f_2).$$ -/
theorem leeDist_ge_min_gen_mm {k q : ℕ} [NeZero q] (hk : 2 ≤ k) (hq2 : 2 ≤ q) (heven : Even q)
    {f₁ f₂ : GenBoolFun (k + k) q}
    (hf₁ : f₁ ∈ selfDualMMSet k q ∪ antiSelfDualMMSet k q)
    (hf₂ : f₂ ∈ selfDualMMSet k q ∪ antiSelfDualMMSet k q)
    (hne : f₁ ≠ f₂) :
    min (q * 2 ^ (2 * k - 3)) (2 ^ (2 * k)) ≤ leeDist f₁ f₂ := by
  have hpos_dist : 0 < leeDist f₁ f₂ :=
    Nat.pos_of_ne_zero (mt (leeDist_eq_zero_iff f₁ f₂).mp hne)
  have hmem : leeDist f₁ f₂ ∈ leeSpectrumSet k q := by
    rw [← leeSpectrum_gen_mm (by omega) hq2 heven]
    exact ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hpow2 : 2 ^ (2 * k - 2) = 2 * 2 ^ (2 * k - 3) := by
    have heq : 2 * k - 2 = (2 * k - 3) + 1 := by omega
    rw [heq, pow_succ, mul_comm]
  rcases hmem with hmid | hunion
  · rw [Set.mem_singleton_iff] at hmid
    rw [hmid]
    have hle : (m + m) * 2 ^ (2 * k - 3) ≤ (m + m) * 2 ^ (2 * k - 2) := by
      apply Nat.mul_le_mul_left
      rw [hpow2]
      omega
    exact le_trans (min_le_left _ _) hle
  · rw [Set.mem_iUnion₂] at hunion
    rcases hunion with ⟨w, hw_mem, hr_union⟩
    rw [Finset.mem_range] at hw_mem
    have hw : w ≤ m := by omega
    rw [Set.mem_iUnion₂] at hr_union
    rcases hr_union with ⟨r, hr_mem, hcases⟩
    have hr : r < k := Finset.mem_range.mp hr_mem
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_zero] at hcases
      rcases hcases with hd1 | hd2
      · have h2k : 2 ^ (2 * k) = 4 * 2 ^ (2 * k - 2) := by
          have heq : 2 * k = (2 * k - 2) + 2 := by omega
          conv_lhs => rw [heq, pow_add]
          ring
        have hval : leeDist f₁ f₂ = (m - w) * 2 ^ (2 * k) := by
          rw [hd1, h2k]
          have hle : w * (4 * 2 ^ (2 * k - 2)) ≤
              (m + m) * 2 ^ (2 * k - 2) + (m + m) * 2 ^ (2 * k - 2) := by
            nlinarith [Nat.zero_le (2 ^ (2 * k - 2))]
          zify [hw, hle]; ring
        have hmw_pos : 1 ≤ m - w := by
          by_contra h0; push Not at h0
          have hmw0 : m - w = 0 := by omega
          rw [hmw0, zero_mul] at hval
          omega
        have hge : 2 ^ (2 * k) ≤ leeDist f₁ f₂ := by
          rw [hval]; exact Nat.le_mul_of_pos_left _ hmw_pos
        exact le_trans (min_le_right _ _) hge
      · rw [Set.mem_singleton_iff, Nat.sub_self, zero_add] at hd2
        have hw_pos : 1 ≤ w := by
          by_contra h0; push Not at h0
          have hw0 : w = 0 := by omega
          rw [hw0, zero_mul] at hd2
          omega
        have hge : 2 ^ (2 * k) ≤ leeDist f₁ f₂ := by
          rw [hd2]; exact Nat.le_mul_of_pos_left _ hw_pos
        exact le_trans (min_le_right _ _) hge
    · have hr1 : 1 ≤ r := by omega
      have hp_base : 2 ^ (2 * k - 3) = 2 ^ (r - 1) * 2 ^ (2 * k - 2 - r) := by
        rw [← pow_add]; congr 1; omega
      have hp_2 : 2 ^ (2 * k - 2) = 2 * 2 ^ (r - 1) * 2 ^ (2 * k - 2 - r) := by
        rw [hpow2, hp_base]; ring
      have hp_r : 2 ^ (2 * k - r) = 4 * 2 ^ (2 * k - 2 - r) := by
        have heq : 2 * k - r = (2 * k - 2 - r) + 2 := by omega
        conv_lhs => rw [heq, pow_add]
        ring
      have hpow_ge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
      set P := 2 ^ (2 * k - 2 - r)
      set Q := 2 ^ (r - 1)
      rcases hcases with hd1 | hd2
      · have hge : (m + m) * 2 ^ (2 * k - 3) ≤ leeDist f₁ f₂ := by
          rw [hd1, hp_base, hp_2, hp_r]
          have hadd_le : (m + m) * (Q * P) + w * (4 * P) ≤
              (m + m) * (2 * Q * P) + (m + m) * P := by
            have hc : (m + m) * Q + 4 * w ≤ (m + m) * (2 * Q) + (m + m) := by nlinarith
            have hm1 := Nat.mul_le_mul_right P hc
            calc
              (m + m) * (Q * P) + w * (4 * P) = ((m + m) * Q + 4 * w) * P := by ring
              _ ≤ ((m + m) * (2 * Q) + (m + m)) * P := hm1
              _ = (m + m) * (2 * Q * P) + (m + m) * P := by ring
          exact Nat.le_sub_of_add_le hadd_le
        exact le_trans (min_le_left _ _) hge
      · rw [Set.mem_singleton_iff] at hd2
        have hge : (m + m) * 2 ^ (2 * k - 3) ≤ leeDist f₁ f₂ := by
          rw [hd2, hp_base, hp_2]
          have hsub_le : (m + m) * (Q * P) ≤ (m + m) * (2 * Q * P) - (m + m) * P := by
            apply Nat.le_sub_of_add_le
            have hc : (m + m) * Q + (m + m) ≤ (m + m) * (2 * Q) := by nlinarith
            have hm1 := Nat.mul_le_mul_right P hc
            calc
              (m + m) * (Q * P) + (m + m) * P = ((m + m) * Q + (m + m)) * P := by ring
              _ ≤ ((m + m) * (2 * Q)) * P := hm1
              _ = (m + m) * (2 * Q * P) := by ring
          exact le_trans hsub_le (Nat.le_add_right _ _)
        exact le_trans (min_le_left _ _) hge

/-- **Sharp Repaired Subsection 4.2 Proposition (attainment)**:
For every $k \ge 2$ and even $q \ge 2$, the bound $\min(q \cdot 2^{2k - 3}, 2^{2k})$ is attained
by a pair of distinct functions in $\mathrm{SB}_{\mathcal{GM}^q}^+(2k)$. -/
theorem exists_leeDist_eq_min_gen_mm {k q : ℕ} [NeZero q] (hk : 2 ≤ k) (hq2 : 2 ≤ q)
    (heven : Even q) :
    ∃ f₁ ∈ selfDualMMSet k q, ∃ f₂ ∈ selfDualMMSet k q,
      f₁ ≠ f₂ ∧ leeDist f₁ f₂ = min (q * 2 ^ (2 * k - 3)) (2 ^ (2 * k)) := by
  by_cases hq8 : q ≤ 8
  · have hmin : min (q * 2 ^ (2 * k - 3)) (2 ^ (2 * k)) = q * 2 ^ (2 * k - 3) := by
      apply min_eq_left
      have hpow : 2 ^ (2 * k) = 8 * 2 ^ (2 * k - 3) := by
        have heq : 2 * k = (2 * k - 3) + 3 := by omega
        conv_lhs => rw [heq, pow_add]
        ring
      rw [hpow]
      exact Nat.mul_le_mul_right _ hq8
    rw [hmin]
    have hr1 : 1 < k := by omega
    rcases (exists_selfDualMM_bool_hammingDist hr1).1 with ⟨h₁, hh₁, h₂, hh₂, hd_sub⟩
    let f₁ : GenBoolFun (k + k) q := fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₁ z).val : ZMod q) + 0
    let f₂ : GenBoolFun (k + k) q := fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₂ z).val : ZMod q) + 0
    have hf₁ : f₁ ∈ selfDualMMSet k q :=
      (mem_genMM_iff_exists_bool_lift hq2 heven).1.mpr ⟨h₁, hh₁, 0, rfl⟩
    have hf₂ : f₂ ∈ selfDualMMSet k q :=
      (mem_genMM_iff_exists_bool_lift hq2 heven).1.mpr ⟨h₂, hh₂, 0, rfl⟩
    have hdist : leeDist f₁ f₂ = q * 2 ^ (2 * k - 3) := by
      rw [leeDist_bool_lift heven, hd_sub, sub_self, leeWeight_zero, mul_zero, zero_add,
        tsub_zero]
      rcases heven with ⟨m, rfl⟩
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv]
      have hp1 : 2 ^ (2 * k - 1) = 4 * 2 ^ (2 * k - 3) := by
        have heq : 2 * k - 1 = (2 * k - 3) + 2 := by omega
        conv_lhs => rw [heq, pow_add]
        ring
      have hp2 : 2 ^ (2 * k - 1 - 1) = 2 * 2 ^ (2 * k - 3) := by
        have heq : 2 * k - 1 - 1 = (2 * k - 3) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      rw [hp1, hp2]
      have hsub : 4 * 2 ^ (2 * k - 3) - 2 * 2 ^ (2 * k - 3) = 2 * 2 ^ (2 * k - 3) := by omega
      rw [hsub]; ring
    have hne : f₁ ≠ f₂ := by
      intro h; rw [h, leeDist_self] at hdist
      have hpos : 0 < q * 2 ^ (2 * k - 3) := Nat.mul_pos (by omega) (by positivity)
      omega
    exact ⟨f₁, hf₁, f₂, hf₂, hne, hdist⟩
  · have hmin : min (q * 2 ^ (2 * k - 3)) (2 ^ (2 * k)) = 2 ^ (2 * k) := by
      apply min_eq_right
      have hpow : 2 ^ (2 * k) = 8 * 2 ^ (2 * k - 3) := by
        have heq : 2 * k = (2 * k - 3) + 3 := by omega
        conv_lhs => rw [heq, pow_add]
        ring
      rw [hpow]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [hmin]
    let L : Matrix (Fin k) (Fin k) (ZMod 2) := 1
    have hL : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) := Submonoid.one_mem _
    have hb0 : Even (hammingNorm (0 : Fin k → ZMod 2)) := by simp
    let f₁ : GenBoolFun (k + k) q := genMMParamFun L 0 0
    let f₂ : GenBoolFun (k + k) q := genMMParamFun L 0 1
    have hf₁ : f₁ ∈ selfDualMMSet k q :=
      (mem_selfDualMMSet_iff hq2 heven).mpr ⟨L, hL, 0, hb0, 0, rfl⟩
    have hf₂ : f₂ ∈ selfDualMMSet k q :=
      (mem_selfDualMMSet_iff hq2 heven).mpr ⟨L, hL, 0, hb0, 1, rfl⟩
    have hdist : leeDist f₁ f₂ = 2 ^ (2 * k) := by
      rw [leeDist_def]
      have hpt : ∀ z : Fin (k + k) → ZMod 2, leeWeight (f₁ z - f₂ z) = 1 := by
        intro z
        have hdiff : f₁ z - f₂ z = -1 := by simp only [f₁, f₂, genMMParamFun_def]; ring
        have h1lt : Fact (1 < q) := ⟨by omega⟩
        rw [hdiff, leeWeight_neg, leeWeight_def, ZMod.val_one]
        omega
      simp_rw [hpt]
      simp [Fintype.card_pi, show k + k = 2 * k by ring]
    have hne : f₁ ≠ f₂ := by
      intro h; rw [h, leeDist_self] at hdist
      have hpos : 0 < 2 ^ (2 * k) := by positivity
      omega
    exact ⟨f₁, hf₁, f₂, hf₂, hne, hdist⟩

/-- **Counterexample to Subsection 4.2 Corollary for Hamming distance (lines 512–514)**:
For $q = 4 \ne 2$ and $n = 4$ ($k = 2$), there exist two distinct self-dual quaternary
Maiorana–McFarland bent functions $f_1, f_2 \in \mathrm{SB}_{\mathcal{GM}^4}^+(4)$ at Hamming
distance $2^{4 - 2} = 4$. -/
theorem counterexample_corollary_hamming_q4_n4 :
    ∃ f₁ ∈ selfDualMMSet 2 4, ∃ f₂ ∈ selfDualMMSet 2 4,
      f₁ ≠ f₂ ∧ hammingDist f₁ f₂ = 2 ^ (4 - 2) := by
  rcases (exists_selfDualMM_bool_hammingDist (by norm_num : 1 < 2)).1 with
    ⟨h₁, hh₁, h₂, hh₂, hd⟩
  let f₁ : GenBoolFun (2 + 2) 4 := fun z ↦ ((4 / 2 : ℕ) : ZMod 4) * ((h₁ z).val : ZMod 4) + 0
  let f₂ : GenBoolFun (2 + 2) 4 := fun z ↦ ((4 / 2 : ℕ) : ZMod 4) * ((h₂ z).val : ZMod 4) + 0
  have hf₁ : f₁ ∈ selfDualMMSet 2 4 :=
    (mem_genMM_iff_exists_bool_lift (by norm_num) ⟨2, rfl⟩).1.mpr ⟨h₁, hh₁, 0, rfl⟩
  have hf₂ : f₂ ∈ selfDualMMSet 2 4 :=
    (mem_genMM_iff_exists_bool_lift (by norm_num) ⟨2, rfl⟩).1.mpr ⟨h₂, hh₂, 0, rfl⟩
  have hdist : hammingDist f₁ f₂ = 4 := by
    rw [(hammingDist_bool_lift (by norm_num) ⟨2, rfl⟩ h₁ h₂ 0 0).1 (sub_self 0), hd]
    norm_num
  have hne : f₁ ≠ f₂ := by
    intro h; rw [h, hammingDist_self] at hdist; norm_num at hdist
  exact ⟨f₁, hf₁, f₂, hf₂, hne, hdist⟩

/-- **Sharp Repaired Subsection 4.2 Corollary (for Lee distance)**:
For every $k \ge 2$ ($n = 2k \ge 4$) and even $q \ge 2$, the generalized Reed–Muller quadratic
minimal Lee distance $2^{2k - 2}$ is attained between distinct functions in
$\mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup \mathrm{SB}_{\mathcal{GM}^q}^-(2k)$ if and only if
$q = 2$. -/
theorem exists_distinct_leeDist_eq_two_pow_sub_two_iff {k q : ℕ} [NeZero q]
    (hk : 2 ≤ k) (hq2 : 2 ≤ q) (heven : Even q) :
    (∃ f₁ ∈ selfDualMMSet k q ∪ antiSelfDualMMSet k q,
      ∃ f₂ ∈ selfDualMMSet k q ∪ antiSelfDualMMSet k q,
        f₁ ≠ f₂ ∧ leeDist f₁ f₂ = 2 ^ (2 * k - 2)) ↔ q = 2 := by
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, hne, hdist⟩
    have hge := leeDist_ge_min_gen_mm hk hq2 heven hf₁ hf₂ hne
    rw [hdist] at hge
    by_contra hq_ne
    rcases heven with ⟨m, rfl⟩
    have hm2 : 2 ≤ m := by omega
    have h1 : 2 ^ (2 * k - 2) < (m + m) * 2 ^ (2 * k - 3) := by
      have hp : 2 ^ (2 * k - 2) = 2 * 2 ^ (2 * k - 3) := by
        have heq : 2 * k - 2 = (2 * k - 3) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      rw [hp]
      have hpos : 0 < 2 ^ (2 * k - 3) := by positivity
      nlinarith
    have h2 : 2 ^ (2 * k - 2) < 2 ^ (2 * k) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt : 2 ^ (2 * k - 2) < min ((m + m) * 2 ^ (2 * k - 3)) (2 ^ (2 * k)) :=
      lt_min h1 h2
    omega
  · rintro rfl
    rcases exists_leeDist_eq_min_gen_mm hk (by norm_num) ⟨1, rfl⟩ with
      ⟨f₁, hf₁, f₂, hf₂, hne, hdist⟩
    have hmin : min (2 * 2 ^ (2 * k - 3)) (2 ^ (2 * k)) = 2 ^ (2 * k - 2) := by
      have hp : 2 * 2 ^ (2 * k - 3) = 2 ^ (2 * k - 2) := by
        have heq : 2 * k - 2 = (2 * k - 3) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      rw [hp]
      exact min_eq_left (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hmin] at hdist
    exact ⟨f₁, Or.inl hf₁, f₂, Or.inl hf₂, hne, hdist⟩

end Papers.arxiv_2107_13538
