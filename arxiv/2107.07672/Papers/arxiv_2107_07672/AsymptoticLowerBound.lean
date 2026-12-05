module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Andrii Riazanov,
   "Linear Programming Bounds for Almost-Balanced Binary Codes", arXiv:2107.07672 (v1),
   https://arxiv.org/abs/2107.07672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07672.KrawtchoukZeros

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import PaperLib.InformationTheory.Coding.EntropyTail

/-!
# Asymptotic Samorodnitsky-Type LP Lower Bound for Almost-Balanced Codes (Section 4)

This module formalizes Section 4 of Venkatesan Guruswami and Andrii Riazanov,
*"Linear Programming Bounds for Almost-Balanced Binary Codes"* (`arXiv:2107.07672v1`):

1. **Samorodnitsky's reflected primal LP vector (Lemma 5)**:
   - `samorodnitskyPrimalVec`: sets $a_0 = 1$, $a_d = a_{n-d} = \varepsilon (d + 1)\binom{n}{d}$,
     $a_k = \varepsilon\binom{n}{k}$ for $d < k < n - d$, and $a_k = 0$ otherwise, with
     $\varepsilon = \frac{1}{4n}\sqrt{\frac{\binom{n}{\lfloor x_d \rfloor}}{2^n \binom{n}{d}}}$.
   - `isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec`: proves primal feasibility of
     `samorodnitskyPrimalVec n d` for even $d$ with $2 \le d$ and $2d < n$ by splitting the
     MacWilliams transform according to the parity of $s$, using Krawtchouk reciprocity,
     reflection symmetry, binomial orthogonality, and `samorodnitsky_krawtchouk_sum_bound`.
   - `sum_samorodnitskyPrimalVec_ge`: lower bounds $\sum_{k=0}^n a_k$ by
     $\varepsilon \sum_{k=d}^{n-d} \binom{n}{k}$.
2. **Asymptotic LP rate lower bound (Theorem 2)**:
   - `almostBalancedLPBound_anti_right`: monotonicity of $B_{LP}(n, d)$ in $d$.
   - `eventually_half_pow_le_sum_central_choose`: binomial tail concentration showing
     $\sum_{k=d_n}^{n-d_n} \binom{n}{k} \ge 2^{n-1}$ eventually whenever $d_n / n \to \delta \in
     (0, 1/2)$, proved via `TauCeti.binomLtTailProb_le_rpow_qaryEntropyBase`.
   - `tendsto_almostBalancedLPRate_ge_avg_gv_mrrw` (Theorem 2): proves
     $$R^{\mathrm{bal}}_{LP}(\delta) \ge \frac{R_{GV}(\delta) + R_{MRRW}(\delta)}{2}$$
     for every $\delta \in (0, 1/2)$.

## Main declarations

- `samorodnitskyPrimalVec`, `samorodnitskyPrimalVec_def`,
  `isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec`, `sum_samorodnitskyPrimalVec_ge`
- `almostBalancedLPBound_anti_right`, `eventually_half_pow_le_sum_central_choose`,
  `tendsto_almostBalancedLPRate_ge_avg_gv_mrrw`

## Source correspondence

- `main.tex` (`arXiv:2107.07672v1`, Section 4, lines 664–774):
  - Lemma 5: `samorodnitskyPrimalVec`,
    `isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec`
  - Theorem 2: `tendsto_almostBalancedLPRate_ge_avg_gv_mrrw`

## Formalization notes

- Lemma 5 (`main.tex:692–702`) omits the parity hypothesis that $d$ is even
  (inherited from Samorodnitsky's construction); for odd $d$ (e.g. $(n, d) = (120, 31)$) the
  MacWilliams inequality at $s = 120$ fails.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2107_07672

/-! ### 1. Samorodnitsky's Primal LP Solution (`lem:bal_Samor`) -/

section PrimalFeasibility

/-- Samorodnitsky's reflected primal vector $a_0, \dots, a_n$ for almost-balanced binary codes of
block length `n` and minimum/maximum distance parameter `d`:
- $a_0 = 1$,
- $a_d = a_{n-d} = \varepsilon (d + 1) \binom{n}{d}$,
- $a_k = \varepsilon \binom{n}{k}$ for $d < k < n - d$,
- $a_k = 0$ otherwise. -/
noncomputable def samorodnitskyPrimalVec (n d : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i.1 = 0 then 1
  else if i.1 = d ∨ i.1 = n - d then
    samorodnitskyEps n d * ((d : ℝ) + 1) * (n.choose d : ℝ)
  else if d < i.1 ∧ i.1 < n - d then
    samorodnitskyEps n d * (n.choose i.1 : ℝ)
  else 0

/-- Definitional expansion of `samorodnitskyPrimalVec`. -/
theorem samorodnitskyPrimalVec_def (n d : ℕ) (i : Fin (n + 1)) :
    samorodnitskyPrimalVec n d i =
      if i.1 = 0 then 1
      else if i.1 = d ∨ i.1 = n - d then
        samorodnitskyEps n d * ((d : ℝ) + 1) * (n.choose d : ℝ)
      else if d < i.1 ∧ i.1 < n - d then
        samorodnitskyEps n d * (n.choose i.1 : ℝ)
      else 0 :=
  rfl

/-- Expansion of a weighted sum against `samorodnitskyPrimalVec n d` for `2 ≤ d` and `2 * d < n`
(equations `(13)`–`(14)` in `arXiv:2107.07672v1`). -/
theorem sum_samorodnitskyPrimalVec_mul {n d : ℕ} (hd2 : 2 ≤ d) (hdn : 2 * d < n)
    (f : ℕ → ℝ) :
    ∑ k : Fin (n + 1), samorodnitskyPrimalVec n d k * f k.1 =
      f 0 + samorodnitskyEps n d * (∑ k ∈ Finset.Icc d (n - d), (n.choose k : ℝ) * f k) +
        samorodnitskyEps n d * (d : ℝ) * (n.choose d : ℝ) * (f d + f (n - d)) := by
  have hd_lt_nd : d < n - d := by omega
  have hnd_lt_n : n - d < n := by omega
  have hch_symm : (n.choose (n - d) : ℝ) = (n.choose d : ℝ) := by
    rw [Nat.choose_symm (by omega)]
  let aNat : ℕ → ℝ := fun k ↦
    if hk : k < n + 1 then samorodnitskyPrimalVec n d ⟨k, hk⟩ else 0
  have haNat_eq : ∀ (k : ℕ) (hk : k < n + 1), aNat k = samorodnitskyPrimalVec n d ⟨k, hk⟩ := by
    intro k hk; simp [aNat, Nat.lt_succ_iff.mp hk]
  have hto_range :
      ∑ k : Fin (n + 1), samorodnitskyPrimalVec n d k * f k.1 =
        ∑ k ∈ Finset.range (n + 1), aNat k * f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [haNat_eq k.1 k.2]
  rw [hto_range]
  have hIcc1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k; simp
  have hIccd : Finset.Icc d (n - d) = Finset.Ico d (n - d + 1) := by
    ext k; simp
  have hIocnd : Finset.Ioc (n - d) n = Finset.Ico (n - d + 1) (n + 1) := by
    ext k; simp
  have hsplit1 :
      ∑ k ∈ Finset.range (n + 1), aNat k * f k =
        aNat 0 * f 0 + ∑ k ∈ Finset.Icc 1 n, aNat k * f k := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun k ↦ aNat k * f k) (by omega : 0 ≤ 1) (by omega : 1 ≤ n + 1),
      ← Finset.range_eq_Ico, Finset.range_one, Finset.sum_singleton, hIcc1]
  rw [hsplit1]
  have ha0 : aNat 0 = 1 := by
    simp [aNat, samorodnitskyPrimalVec]
  rw [ha0, one_mul]
  have hsplit2 :
      ∑ k ∈ Finset.Icc 1 n, aNat k * f k =
        (∑ k ∈ Finset.Ico 1 d, aNat k * f k) +
          (∑ k ∈ Finset.Icc d (n - d), aNat k * f k) +
          (∑ k ∈ Finset.Ioc (n - d) n, aNat k * f k) := by
    rw [hIcc1, hIccd, hIocnd]
    rw [← Finset.sum_Ico_consecutive (fun k ↦ aNat k * f k)
      (by omega : 1 ≤ d) (by omega : d ≤ n + 1)]
    rw [← Finset.sum_Ico_consecutive (fun k ↦ aNat k * f k)
      (by omega : d ≤ n - d + 1) (by omega : n - d + 1 ≤ n + 1)]
    ring
  rw [hsplit2]
  have hlo_zero : ∑ k ∈ Finset.Ico 1 d, aNat k * f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hne0 : k ≠ 0 := by omega
    have hned : k ≠ d := by omega
    have hnend : k ≠ n - d := by omega
    have hnot : ¬(d < k ∧ k < n - d) := by omega
    simp [aNat, samorodnitskyPrimalVec, hne0, hned, hnend, hnot]
  have hhi_zero : ∑ k ∈ Finset.Ioc (n - d) n, aNat k * f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ioc] at hk
    have hne0 : k ≠ 0 := by omega
    have hned : k ≠ d := by omega
    have hnend : k ≠ n - d := by omega
    have hnot : ¬(d < k ∧ k < n - d) := by omega
    simp [aNat, samorodnitskyPrimalVec, hne0, hned, hnend, hnot]
  rw [hlo_zero, hhi_zero, zero_add, add_zero]
  have hmid :
      ∑ k ∈ Finset.Icc d (n - d), aNat k * f k =
        samorodnitskyEps n d * (∑ k ∈ Finset.Icc d (n - d), (n.choose k : ℝ) * f k) +
          samorodnitskyEps n d * (d : ℝ) * (n.choose d : ℝ) * (f d + f (n - d)) := by
    have hrew :
        ∑ k ∈ Finset.Icc d (n - d), aNat k * f k =
          ∑ k ∈ Finset.Icc d (n - d),
            (samorodnitskyEps n d * ((n.choose k : ℝ) * f k) +
              (if k = d then samorodnitskyEps n d * (d : ℝ) * (n.choose d : ℝ) * f d else 0) +
              (if k = n - d then samorodnitskyEps n d * (d : ℝ) * (n.choose d : ℝ) * f (n - d)
                else 0)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hkn1 : k < n + 1 := by omega
      by_cases hkd : k = d
      · subst hkd
        have hne0 : k ≠ 0 := by omega
        have hnend : k ≠ n - k := by omega
        simp only [aNat, hkn1, ↓reduceDIte, samorodnitskyPrimalVec, hne0, ↓reduceIte,
          true_or, hnend]
        ring
      · by_cases hknd : k = n - d
        · subst hknd
          have hne0 : n - d ≠ 0 := by omega
          simp only [aNat, hkn1, ↓reduceDIte, samorodnitskyPrimalVec, hne0, ↓reduceIte,
            hkd, or_true, hch_symm]
          ring
        · have hne0 : k ≠ 0 := by omega
          have hbetween : d < k ∧ k < n - d := ⟨by omega, by omega⟩
          simp only [aNat, hkn1, ↓reduceDIte, samorodnitskyPrimalVec, hne0, ↓reduceIte,
            hkd, hknd, or_self, hbetween, and_self, add_zero]
          ring
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd_mem : d ∈ Finset.Icc d (n - d) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hnd_mem : n - d ∈ Finset.Icc d (n - d) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_ite_eq' (Finset.Icc d (n - d)) d,
      Finset.sum_ite_eq' (Finset.Icc d (n - d)) (n - d)]
    simp only [hd_mem, hnd_mem, ↓reduceIte]
    ring
  rw [hmid]
  ring

/-- **Primal feasibility of Samorodnitsky's reflected vector (Lemma `lem:bal_Samor`)**:
for even `d` with `2 ≤ d` and `2 * d < n`, `samorodnitskyPrimalVec n d` is feasible for the
almost-balanced Delsarte primal linear program `(\mathcal{BP})`. -/
theorem isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec {n d : ℕ}
    (hd_even : Even d) (hd2 : 2 ≤ d) (hdn : 2 * d < n) :
    IsAlmostBalancedLPPrimalFeasible n d (samorodnitskyPrimalVec n d) := by
  have heps_nn : 0 ≤ samorodnitskyEps n d := samorodnitskyEps_nonneg n d
  refine isAlmostBalancedLPPrimalFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [samorodnitskyPrimalVec]
  · intro i hi1 hid
    have hne0 : i.1 ≠ 0 := by omega
    have hned : i.1 ≠ d := by omega
    have hnend : i.1 ≠ n - d := by omega
    have hnot : ¬(d < i.1 ∧ i.1 < n - d) := by omega
    simp [samorodnitskyPrimalVec, hne0, hned, hnend, hnot]
  · intro i hhi
    have hne0 : i.1 ≠ 0 := by omega
    have hned : i.1 ≠ d := by omega
    have hnend : i.1 ≠ n - d := by omega
    have hnot : ¬(d < i.1 ∧ i.1 < n - d) := by omega
    simp [samorodnitskyPrimalVec, hne0, hned, hnend, hnot]
  · intro i
    dsimp [samorodnitskyPrimalVec]
    split_ifs <;> positivity
  · intro s
    rcases Nat.eq_zero_or_pos s.1 with hs0 | hs1
    · rw [hs0]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hk_nn : 0 ≤ samorodnitskyPrimalVec n d k := by
        dsimp [samorodnitskyPrimalVec]
        split_ifs <;> positivity
      have hK0 : (TauCeti.krawtchouk 2 n 0 k.1 : ℝ) = 1 := by
        have h := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_zero n k.1)
        push_cast at h
        exact h
      rw [hK0, mul_one]
      exact hk_nn
    · have hsn : s.1 ≤ n := Nat.lt_succ_iff.mp s.2
      rw [sum_samorodnitskyPrimalVec_mul hd2 hdn (fun k ↦ (TauCeti.krawtchouk 2 n s.1 k : ℝ))]
      have hKs0 : (TauCeti.krawtchouk 2 n s.1 0 : ℝ) = (n.choose s.1 : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n s.1)
        push_cast at h
        exact h
      have hrec_mid :
          ∑ k ∈ Finset.Icc d (n - d), (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) =
            (n.choose s.1 : ℝ) *
              ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le n d)
        exact krawtchouk_two_reciprocity_real hkn hsn
      have hrec_d :
          (n.choose d : ℝ) *
              ((TauCeti.krawtchouk 2 n s.1 d : ℝ) + (TauCeti.krawtchouk 2 n s.1 (n - d) : ℝ)) =
            (n.choose s.1 : ℝ) *
              ((TauCeti.krawtchouk 2 n d s.1 : ℝ) + (TauCeti.krawtchouk 2 n (n - d) s.1 : ℝ)) := by
        have hch_symm : (n.choose (n - d) : ℝ) = (n.choose d : ℝ) := by
          rw [Nat.choose_symm (by omega)]
        rw [mul_add, krawtchouk_two_reciprocity_real (by omega : d ≤ n) hsn,
          ← hch_symm, krawtchouk_two_reciprocity_real (Nat.sub_le n d) hsn, mul_add]
      rw [hKs0, hrec_mid, mul_assoc (samorodnitskyEps n d * (d : ℝ)) (n.choose d : ℝ), hrec_d]
      have hfactor :
          (n.choose s.1 : ℝ) +
              samorodnitskyEps n d *
                ((n.choose s.1 : ℝ) *
                  ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ)) +
              samorodnitskyEps n d * (d : ℝ) *
                ((n.choose s.1 : ℝ) *
                  ((TauCeti.krawtchouk 2 n d s.1 : ℝ) +
                    (TauCeti.krawtchouk 2 n (n - d) s.1 : ℝ))) =
            (n.choose s.1 : ℝ) *
              (1 + samorodnitskyEps n d *
                ((∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ)) +
                  (d : ℝ) * ((TauCeti.krawtchouk 2 n d s.1 : ℝ) +
                    (TauCeti.krawtchouk 2 n (n - d) s.1 : ℝ)))) := by
        ring
      rw [hfactor]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rcases Nat.even_or_odd s.1 with hs_even | hs_odd
      · -- Even `s`: apply binomial orthogonality and Samorodnitsky's sum bound
        have hsym_d :
            (TauCeti.krawtchouk 2 n (n - d) s.1 : ℝ) = (TauCeti.krawtchouk 2 n d s.1 : ℝ) := by
          rw [krawtchouk_two_sub_left_real (by omega : d ≤ n) hsn, hs_even.neg_one_pow, one_mul]
        have horth := sum_binom_mul_krawtchouk_eq (n := n) (s := 0) (t := s.1) (Nat.zero_le n) hsn
        have h0nes : (0 : ℕ) ≠ s.1 := by omega
        simp only [h0nes, ↓reduceIte] at horth
        have hK0_row : ∀ k : ℕ, (TauCeti.krawtchouk 2 n 0 k : ℝ) = 1 := fun k ↦ by
          have h := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_zero n k)
          push_cast at h
          exact h
        simp only [hK0_row, mul_one] at horth
        have horth' :
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) = 0 := by
          have hmul := congrArg (· * (2 : ℝ) ^ n) horth
          simp only [zero_mul, Finset.sum_mul] at hmul
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hmul
          field_simp [h2]
        have hIccd : Finset.Icc d (n - d) = Finset.Ico d (n - d + 1) := by
          ext k; simp
        have hIocnd : Finset.Ioc (n - d) n = Finset.Ico (n - d + 1) (n + 1) := by
          ext k; simp
        have hdecomp :
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) =
              (∑ k ∈ Finset.range d, (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ)) +
                (∑ k ∈ Finset.Icc d (n - d),
                  (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ)) +
                (∑ k ∈ Finset.Ioc (n - d) n,
                  (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ)) := by
          conv_lhs => rw [Finset.range_eq_Ico]
          rw [hIccd, hIocnd]
          rw [← Finset.sum_Ico_consecutive
            (fun k ↦ (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ))
            (Nat.zero_le d) (by omega : d ≤ n + 1)]
          rw [← Finset.sum_Ico_consecutive
            (fun k ↦ (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ))
            (by omega : d ≤ n - d + 1) (by omega : n - d + 1 ≤ n + 1)]
          rw [← Finset.range_eq_Ico]
          ring
        have htail_eq :
            ∑ k ∈ Finset.Ioc (n - d) n, (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) =
              ∑ k ∈ Finset.range d, (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) := by
          refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_Ioc] at hk
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb heq
            rw [Finset.mem_Ioc] at ha hb
            omega
          · intro m hm
            have hm' : m < d := Finset.mem_range.mp hm
            refine ⟨n - m, Finset.mem_Ioc.mpr ⟨by omega, Nat.sub_le n m⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Ioc] at hk
            have hsub_r := congrArg (Int.cast (R := ℝ))
              (Krawtchouk.tauCeti_two_sub_right (j := s.1) hk.2)
            push_cast at hsub_r
            rw [Nat.choose_symm hk.2, hsub_r, hs_even.neg_one_pow, one_mul]
        have hsum_mid_eq :
            (n.choose s.1 : ℝ) * ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ) =
              (n.choose s.1 : ℝ) *
                (-2 * ∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s.1 : ℝ)) := by
          rw [← hrec_mid]
          have hrange_rec :
              ∑ k ∈ Finset.range d, (n.choose k : ℝ) * (TauCeti.krawtchouk 2 n s.1 k : ℝ) =
                (n.choose s.1 : ℝ) * ∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s.1 : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact krawtchouk_two_reciprocity_real ((Finset.mem_range.mp hk).le.trans (by omega)) hsn
          rw [hdecomp, htail_eq, hrange_rec] at horth'
          linarith
        have hch_s_pos : (0 : ℝ) < (n.choose s.1 : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hsn)
        have hsum_cancel :
            ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ) =
              -2 * ∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s.1 : ℝ) :=
          mul_left_cancel₀ hch_s_pos.ne' hsum_mid_eq
        rw [hsym_d, hsum_cancel]
        have hbound := samorodnitsky_krawtchouk_sum_bound hd_even hd2 (by omega : 2 * d ≤ n) hsn
        linarith
      · -- Odd `s`: reflection cancellation makes the perturbation vanish identically
        have hsym_d :
            (TauCeti.krawtchouk 2 n (n - d) s.1 : ℝ) = -(TauCeti.krawtchouk 2 n d s.1 : ℝ) := by
          rw [krawtchouk_two_sub_left_real (by omega : d ≤ n) hsn, hs_odd.neg_one_pow]
          ring
        have hsum_odd :
            ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ) = 0 := by
          have hrefl :
              ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ) =
                ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n (n - k) s.1 : ℝ) := by
            refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_Icc] at hk ⊢
              exact ⟨by omega, by omega⟩
            · intro a ha b hb heq
              rw [Finset.mem_Icc] at ha hb
              have han : a ≤ n := ha.2.trans (Nat.sub_le n d)
              have hbn : b ≤ n := hb.2.trans (Nat.sub_le n d)
              omega
            · intro m hm
              rw [Finset.mem_Icc] at hm
              have hmn : m ≤ n := hm.2.trans (Nat.sub_le n d)
              refine ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le n d)
              rw [Nat.sub_sub_self hkn]
          have hneg :
              ∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n (n - k) s.1 : ℝ) =
                -(∑ k ∈ Finset.Icc d (n - d), (TauCeti.krawtchouk 2 n k s.1 : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le n d)
            rw [krawtchouk_two_sub_left_real hkn hsn, hs_odd.neg_one_pow]
            ring
          linarith
        rw [hsym_d, hsum_odd]
        norm_num

/-- Total mass lower bound for Samorodnitsky's primal vector: for `2 ≤ d` and `2 * d < n`,
$\varepsilon \sum_{k=d}^{n-d} \binom{n}{k} \le \sum_{k=0}^n a_k$. -/
theorem sum_samorodnitskyPrimalVec_ge {n d : ℕ} (hd2 : 2 ≤ d) (hdn : 2 * d < n) :
    samorodnitskyEps n d * (∑ k ∈ Finset.Icc d (n - d), (n.choose k : ℝ)) ≤
      ∑ k : Fin (n + 1), samorodnitskyPrimalVec n d k := by
  have h := sum_samorodnitskyPrimalVec_mul hd2 hdn (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  have heps_nn : 0 ≤ samorodnitskyEps n d := samorodnitskyEps_nonneg n d
  have hch_nn : (0 : ℝ) ≤ (n.choose d : ℝ) := Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hextra : 0 ≤ samorodnitskyEps n d * (d : ℝ) * (n.choose d : ℝ) * (1 + 1) := by
    positivity
  linarith

end PrimalFeasibility

/-! ### 2. Monotonicity, Binomial Central Mass, and Theorem `thm:bal_Samor` -/

section AsymptoticLowerBound

/-- Monotonicity of `almostBalancedLPBound n d` in the distance parameter `d`:
for `1 ≤ d₁ ≤ d₂ ≤ n`, $B_{LP}(n, d_2) \le B_{LP}(n, d_1)$. -/
theorem almostBalancedLPBound_anti_right {n d₁ d₂ : ℕ} (hd1 : 1 ≤ d₁) (hd12 : d₁ ≤ d₂)
    (hd2n : d₂ ≤ n) :
    almostBalancedLPBound n d₂ ≤ almostBalancedLPBound n d₁ := by
  rw [almostBalancedLPBound_def, almostBalancedLPBound_def]
  refine csSup_le_csSup ?_ ?_ ?_
  · refine ⟨(2 : ℝ) ^ n, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact TauCeti.sum_le_pow_of_isHammingLPFeasible ha.toIsHammingLPFeasible
  · exact ⟨1, fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0,
      isAlmostBalancedLPPrimalFeasible_single_zero n d₂, by simp⟩
  · rintro y ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    obtain ⟨ha0, halo, hahi, ha_nn, ha_mac⟩ := isAlmostBalancedLPPrimalFeasible_iff.mp ha
    exact isAlmostBalancedLPPrimalFeasible_iff.mpr
      ⟨ha0, fun i hi1 hid ↦ halo i hi1 (by omega), fun i hhi ↦ hahi i (by omega), ha_nn, ha_mac⟩

/-- Binomial central mass concentration: if `δ ∈ (0, 1/2)` and `d_n / n → δ`, then eventually
$\sum_{k=d_n}^{n-d_n} \binom{n}{k} \ge 2^{n-1}$. -/
theorem eventually_half_pow_le_sum_central_choose {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {d : ℕ → ℕ} (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds δ)) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (n - 1) ≤ ∑ k ∈ Finset.Icc (d n) (n - d n), (n.choose k : ℝ) := by
  set γ : ℝ := (δ + 1 / 2) / 2
  have hδ_lt_γ : δ < γ := by dsimp [γ]; linarith [hδ.2]
  have hγ_lt_half : γ < 1 / 2 := by dsimp [γ]; linarith [hδ.2]
  have hγ_pos : 0 < γ := by linarith [hδ.1]
  have hH_lt : Real.qaryEntropyBase 2 γ < 1 := by
    rw [← Real.qaryEntropyReal_natCast 2 γ]
    refine Real.qaryEntropyReal_lt_one (by norm_num) hγ_pos.le (by linarith) ?_
    norm_num
    linarith
  have h_exp_neg : 0 < 1 - Real.qaryEntropyBase 2 γ := sub_pos.mpr hH_lt
  have ht_exp :
      Tendsto (fun n : ℕ ↦ Real.log 2 * (-(n : ℝ) * (1 - Real.qaryEntropyBase 2 γ)))
        atTop atBot := by
    have h1 :
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log 2 * (1 - Real.qaryEntropyBase 2 γ)))
          atTop atTop :=
      Tendsto.atTop_mul_const (mul_pos (Real.log_pos (by norm_num)) h_exp_neg)
        tendsto_natCast_atTop_atTop
    have h2 :
        (fun n : ℕ ↦ Real.log 2 * (-(n : ℝ) * (1 - Real.qaryEntropyBase 2 γ))) =
          fun n : ℕ ↦ -((n : ℝ) * (Real.log 2 * (1 - Real.qaryEntropyBase 2 γ))) := by
      ext n; ring
    rw [h2]
    exact tendsto_neg_atTop_atBot.comp h1
  have ht_rpow :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * (1 - Real.qaryEntropyBase 2 γ)))
        atTop (nhds 0) := by
    have hrew :
        (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * (1 - Real.qaryEntropyBase 2 γ))) =
          fun n : ℕ ↦ Real.exp (Real.log 2 * (-(n : ℝ) * (1 - Real.qaryEntropyBase 2 γ))) := by
      ext n
      exact Real.rpow_def_of_pos (by norm_num) _
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp ht_exp
  have hev_rpow :
      ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ (-(n : ℝ) * (1 - Real.qaryEntropyBase 2 γ)) ≤ 1 / 4 :=
    ht_rpow.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_ratio : ∀ᶠ n : ℕ in atTop, (d n : ℝ) / (n : ℝ) < γ :=
    hd.eventually (Iio_mem_nhds hδ_lt_γ)
  filter_upwards [eventually_ge_atTop 1, hev_ratio, hev_rpow] with n hn1 hratio hrpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdn_lt_γn : (d n : ℝ) < γ * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hratio
  have h2d_lt_n : 2 * d n < n := by
    have hreal : (2 * d n : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hreal
  have htail_bound :
      TauCeti.binomLtTailProb n (1 - 1 / (2 : ℝ)) γ ≤ 1 / 4 := by
    refine (TauCeti.binomLtTailProb_le_rpow_qaryEntropyBase (s := 2) (N := n) (δ := γ)
      (by norm_num) hn1 hγ_pos.le (by norm_num; linarith)).trans ?_
    simpa using hrpow
  have hlow_sum :
      ∑ k ∈ Finset.range (d n), (n.choose k : ℝ) ≤ (2 : ℝ) ^ n / 4 := by
    rw [TauCeti.binomLtTailProb_def] at htail_bound
    have hsub :
        ∑ k ∈ Finset.range (d n), (n.choose k : ℝ) * (1 - 1 / (2 : ℝ)) ^ k *
          (1 - (1 - 1 / (2 : ℝ))) ^ (n - k) ≤
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < γ * (n : ℝ)),
            (n.choose k : ℝ) * (1 - 1 / (2 : ℝ)) ^ k * (1 - (1 - 1 / (2 : ℝ))) ^ (n - k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
      have hkd : k < d n := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact lt_trans (Nat.cast_lt.mpr hkd) hdn_lt_γn
    have hrew_lhs :
        ∑ k ∈ Finset.range (d n), (n.choose k : ℝ) * (1 - 1 / (2 : ℝ)) ^ k *
          (1 - (1 - 1 / (2 : ℝ))) ^ (n - k) =
          (∑ k ∈ Finset.range (d n), (n.choose k : ℝ)) / (2 : ℝ) ^ n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_range.mp hk).le.trans (by omega)
      have hhalf :
          (1 - 1 / (2 : ℝ)) ^ k * (1 - (1 - 1 / (2 : ℝ))) ^ (n - k) = (1 / 2 : ℝ) ^ n := by
        have h1 : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
        simp only [h1, ← pow_add, Nat.add_sub_of_le hkn]
      calc
        (n.choose k : ℝ) * (1 - 1 / (2 : ℝ)) ^ k * (1 - (1 - 1 / (2 : ℝ))) ^ (n - k)
          = (n.choose k : ℝ) * ((1 - 1 / (2 : ℝ)) ^ k * (1 - (1 - 1 / (2 : ℝ))) ^ (n - k)) := by
              ring
        _ = (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n := by rw [hhalf]
        _ = (n.choose k : ℝ) / (2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hrew_lhs, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hsub
    have hcomb := hsub.trans (mul_le_mul_of_nonneg_right htail_bound (by positivity))
    linarith
  have hhigh_sum :
      ∑ k ∈ Finset.Ioc (n - d n) n, (n.choose k : ℝ) ≤ (2 : ℝ) ^ n / 4 := by
    have heq :
        ∑ k ∈ Finset.Ioc (n - d n) n, (n.choose k : ℝ) =
          ∑ k ∈ Finset.range (d n), (n.choose k : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb heq
        rw [Finset.mem_Ioc] at ha hb
        omega
      · intro m hm
        have hm' : m < d n := Finset.mem_range.mp hm
        refine ⟨n - m, Finset.mem_Ioc.mpr ⟨by omega, Nat.sub_le n m⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Nat.choose_symm hk.2]
    rw [heq]
    exact hlow_sum
  have htot : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hIccd : Finset.Icc (d n) (n - d n) = Finset.Ico (d n) (n - d n + 1) := by
    ext k; simp
  have hIocnd : Finset.Ioc (n - d n) n = Finset.Ico (n - d n + 1) (n + 1) := by
    ext k; simp
  have hdecomp :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) =
        (∑ k ∈ Finset.range (d n), (n.choose k : ℝ)) +
          (∑ k ∈ Finset.Icc (d n) (n - d n), (n.choose k : ℝ)) +
          (∑ k ∈ Finset.Ioc (n - d n) n, (n.choose k : ℝ)) := by
    conv_lhs => rw [Finset.range_eq_Ico]
    rw [hIccd, hIocnd]
    rw [← Finset.sum_Ico_consecutive (fun k ↦ (n.choose k : ℝ)) (Nat.zero_le (d n))
      (by omega : d n ≤ n + 1)]
    rw [← Finset.sum_Ico_consecutive (fun k ↦ (n.choose k : ℝ)) (by omega : d n ≤ n - d n + 1)
      (by omega : n - d n + 1 ≤ n + 1)]
    rw [← Finset.range_eq_Ico]
    ring
  have hpow_half : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn1]
  linarith

/-- Helper: `(⌊δ * n⌋₊ : ℝ) / n → δ` as `n → ∞` for `0 < δ`. -/
private lemma tendsto_floor_mul_div_self {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (nhds δ) := by
  have hlo : Tendsto (fun n : ℕ ↦ δ - 1 / (n : ℝ)) atTop (nhds δ) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := δ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [le_div_iff₀ hn_pos,
      show (δ - 1 / (n : ℝ)) * (n : ℝ) = δ * (n : ℝ) - 1 by field_simp [hn_pos.ne']]
    linarith [Nat.lt_floor_add_one (δ * (n : ℝ))]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (by positivity)

/-- Helper: `Real.logb 2 (8 * n) / n → 0` as `n → ∞`. -/
private lemma tendsto_logb_eight_mul_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (8 * (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by
      simp [Real.rpow_one]
  have h8n : Tendsto (fun n : ℕ ↦ 8 * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (8 * (n : ℝ)) / (8 * (n : ℝ))) atTop (nhds 0) := by
    refine (hlog.comp h8n).congr fun n ↦ ?_
    simp [Function.comp_apply, Real.rpow_one]
  have h2 :
      Tendsto (fun n : ℕ ↦ (8 / Real.log 2) * (Real.log (8 * (n : ℝ)) / (8 * (n : ℝ))))
        atTop (nhds ((8 / Real.log 2) * 0)) :=
    h1.const_mul (8 / Real.log 2)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [Real.logb]
  field_simp [hn0]

/-- **Asymptotic Samorodnitsky-type LP lower bound (Theorem `thm:bal_Samor`)**:
for every $\delta \in (0, 1/2)$,
$$R^{\mathrm{bal}}_{LP}(\delta) \ge \frac{R_{GV}(\delta) + R_{MRRW}(\delta)}{2}.$$ -/
theorem tendsto_almostBalancedLPRate_ge_avg_gv_mrrw {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (gilbertVarshamovRate δ + mrrwFirstRate δ) / 2 ≤ almostBalancedLPRate δ := by
  -- Use the even-integer sequence `d' n = 2 * (⌊δ * n⌋₊ / 2 + 1) ≥ ⌊δ * n⌋₊`
  let d' : ℕ → ℕ := fun n ↦ 2 * (⌊δ * (n : ℝ)⌋₊ / 2 + 1)
  have hd'_even : ∀ n : ℕ, Even (d' n) := fun n ↦ even_two_mul _
  have hd'_ge2 : ∀ n : ℕ, 2 ≤ d' n := fun n ↦ by dsimp [d']; omega
  have hfloor_le_d' : ∀ n : ℕ, ⌊δ * (n : ℝ)⌋₊ ≤ d' n := fun n ↦ by dsimp [d']; omega
  have hd'_tendsto : Tendsto (fun n : ℕ ↦ (d' n : ℝ) / (n : ℝ)) atTop (nhds δ) := by
    have hfl := tendsto_floor_mul_div_self hδ.1
    have hup : Tendsto (fun n : ℕ ↦ (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) + 2 / (n : ℝ))
        atTop (nhds (δ + 0)) :=
      hfl.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfl hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast hfloor_le_d' n) hn_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hd'_le : (d' n : ℝ) ≤ (⌊δ * (n : ℝ)⌋₊ : ℝ) + 2 := by
        exact_mod_cast (show d' n ≤ ⌊δ * (n : ℝ)⌋₊ + 2 by dsimp [d']; omega)
      calc
        (d' n : ℝ) / (n : ℝ) ≤ ((⌊δ * (n : ℝ)⌋₊ : ℝ) + 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right hd'_le hn_pos.le
        _ = (⌊δ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) + 2 / (n : ℝ) := add_div _ _ _
  -- Monotone lower approximation `m n = ⌊n/2 - √((d' n - 1)(n - d' n + 2))⌋₊ ≤ ⌊x_{d' n}⌋₊`
  let m : ℕ → ℕ := fun n ↦
    ⌊(n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ))⌋₊
  have hm_tendsto :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop
        (nhds (1 / 2 - Real.sqrt (δ * (1 - δ)))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((d' n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds δ) := by
      have hsub : Tendsto (fun n : ℕ ↦ (d' n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) atTop (nhds (δ - 0)) :=
        hd'_tendsto.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hd1 : 1 ≤ d' n := by have := hd'_ge2 n; omega
      rw [Nat.cast_sub hd1, Nat.cast_one, sub_div]
    have h2 :
        Tendsto (fun n : ℕ ↦ ((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 - δ)) := by
      have hsub :
          Tendsto (fun n : ℕ ↦ 1 - (d' n : ℝ) / (n : ℝ) + 2 / (n : ℝ)) atTop
            (nhds (1 - δ + 0)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hd'_tendsto).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [add_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1,
        hd'_tendsto.eventually (Iio_mem_nhds hδ.2)] with n hn hratio
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hd'_le_n : d' n ≤ n := by
        have : (d' n : ℝ) < (1 / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hratio
        exact_mod_cast (by linarith : (d' n : ℝ) ≤ (n : ℝ))
      rw [Nat.cast_add, Nat.cast_sub hd'_le_n, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
    have hrad :
        Tendsto
          (fun n : ℕ ↦
            1 / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) / (n : ℝ) *
              (((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ))))
          atTop (nhds (1 / 2 - Real.sqrt (δ * (1 - δ)))) :=
      tendsto_const_nhds.sub (h1.mul h2).sqrt
    have hlo :
        Tendsto
          (fun n : ℕ ↦
            (1 / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) / (n : ℝ) *
              (((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ)))) - 1 / (n : ℝ))
          atTop (nhds ((1 / 2 - Real.sqrt (δ * (1 - δ))) - 0)) :=
      hrad.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hrad ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsqrt_scale :
          Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) / (n : ℝ) =
            Real.sqrt (((d' n - 1 : ℕ) : ℝ) / (n : ℝ) *
              (((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ))) := by
        have hrew :
            ((d' n - 1 : ℕ) : ℝ) / (n : ℝ) * (((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ)) =
              (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2 := by ring
        rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      have hfl_gt :
          (n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) - 1 <
            (m n : ℝ) := by
        dsimp [m]
        linarith [Nat.lt_floor_add_one
          ((n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)))]
      have hdiv := div_le_div_of_nonneg_right hfl_gt.le hn_pos.le
      rw [sub_div, sub_div, show ((n : ℝ) / 2) / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne'],
        hsqrt_scale] at hdiv
      exact hdiv
    · have hrad_pos : 0 < 1 / 2 - Real.sqrt (δ * (1 - δ)) := by
        have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 (by linarith [hδ.2])
        have hprod_lt : δ * (1 - δ) < 1 / 4 := by nlinarith [hδ.1, hδ.2]
        have hsqrt_lt : Real.sqrt (δ * (1 - δ)) < 1 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt hprod_pos.le (by linarith)
        linarith
      filter_upwards [eventually_ge_atTop 1, hrad.eventually (Ioi_mem_nhds hrad_pos)] with n hn hr
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsqrt_scale :
          Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) / (n : ℝ) =
            Real.sqrt (((d' n - 1 : ℕ) : ℝ) / (n : ℝ) *
              (((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ))) := by
        have hrew :
            ((d' n - 1 : ℕ) : ℝ) / (n : ℝ) * (((n - d' n + 2 : ℕ) : ℝ) / (n : ℝ)) =
              (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) / (n : ℝ) ^ 2 := by ring
        rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      have harg_nn :
          0 ≤ (n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) := by
        have hdiv_pos :
            0 < ((n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ))) /
              (n : ℝ) := by
          rw [sub_div, show ((n : ℝ) / 2) / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne'],
            hsqrt_scale]
          exact hr
        exact ((div_pos_iff_of_pos_right hn_pos).mp hdiv_pos).le
      have hfl_le :
          (m n : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) :=
        Nat.floor_le harg_nn
      have hdiv := div_le_div_of_nonneg_right hfl_le hn_pos.le
      rw [sub_div, show ((n : ℝ) / 2) / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne'],
        hsqrt_scale] at hdiv
      exact hdiv
  have hm_rho_mem : 1 / 2 - Real.sqrt (δ * (1 - δ)) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 (by linarith [hδ.2])
    have hprod_lt : δ * (1 - δ) < 1 / 4 := by nlinarith [hδ.1, hδ.2]
    have hsqrt_lt : Real.sqrt (δ * (1 - δ)) < 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt hprod_pos.le (by linarith)
    refine ⟨by linarith, by linarith [Real.sqrt_nonneg (δ * (1 - δ))]⟩
  have hlog_m := Real.tendsto_logb_choose_div_of_tendsto hm_rho_mem hm_tendsto
  have hlog_d' := Real.tendsto_logb_choose_div_of_tendsto
    ⟨hδ.1, lt_trans hδ.2 (by norm_num)⟩ hd'_tendsto
  -- Construct the lower-bounding rate sequence `u n` converging to `(R_GV(δ) + R_MRRW(δ)) / 2`
  let u : ℕ → ℝ := fun n ↦
    (1 / 2) *
        (Real.logb 2 (n.choose (m n) : ℝ) / (n : ℝ) + 1 -
          Real.logb 2 (n.choose (d' n) : ℝ) / (n : ℝ)) -
      Real.logb 2 (8 * (n : ℝ)) / (n : ℝ)
  have hu_tendsto :
      Tendsto u atTop (nhds ((gilbertVarshamovRate δ + mrrwFirstRate δ) / 2)) := by
    have hlim_val :
        (1 / 2) *
            (Real.binEntropy (1 / 2 - Real.sqrt (δ * (1 - δ))) / Real.log 2 + 1 -
              Real.binEntropy δ / Real.log 2) - 0 =
          (gilbertVarshamovRate δ + mrrwFirstRate δ) / 2 := by
      rw [gilbertVarshamovRate_def, mrrwFirstRate_def,
        binEntropyBase2_eq_binEntropy_div_log_two, binEntropyBase2_eq_binEntropy_div_log_two]
      ring
    rw [← hlim_val]
    exact (((hlog_m.add tendsto_const_nhds).sub hlog_d').const_mul (1 / 2)).sub
      tendsto_logb_eight_mul_div_atTop
  have hev_central := eventually_half_pow_le_sum_central_choose hδ hd'_tendsto
  have hev_floor_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * (n : ℝ)⌋₊ := by
    filter_upwards [(tendsto_floor_mul_div_self hδ.1).eventually (Ioi_mem_nhds
      (show δ / 2 < δ by linarith [hδ.1])), eventually_ge_atTop 1] with n hr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul := (lt_div_iff₀ hn_pos).mp hr
    have hhalf : 0 < (δ / 2) * (n : ℝ) := mul_pos (half_pos hδ.1) hn_pos
    have hpos : 0 < (⌊δ * (n : ℝ)⌋₊ : ℝ) := lt_trans hhalf hmul
    exact Nat.cast_pos.mp hpos
  have hev_2d'_lt_n : ∀ᶠ n : ℕ in atTop, 2 * d' n < n := by
    filter_upwards [eventually_ge_atTop 1,
      hd'_tendsto.eventually (Iio_mem_nhds hδ.2)] with n hn1 hr
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have : (2 * d' n : ℝ) < (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hr
      linarith
    exact_mod_cast this
  have hev_le :
      ∀ᶠ n : ℕ in atTop,
        u n ≤ Real.logb 2 (almostBalancedLPBound n ⌊δ * (n : ℝ)⌋₊) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hev_central, hev_floor_pos, hev_2d'_lt_n] with
      n hn1 hcentral hfl1 h2d'n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hd'_le_n : d' n ≤ n := by omega
    have hanti : almostBalancedLPBound n (d' n) ≤ almostBalancedLPBound n ⌊δ * (n : ℝ)⌋₊ :=
      almostBalancedLPBound_anti_right hfl1 (hfloor_le_d' n) hd'_le_n
    have hfeas := isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec
      (hd'_even n) (hd'_ge2 n) h2d'n
    have hbound1 :
        samorodnitskyEps n (d' n) * (2 : ℝ) ^ (n - 1) ≤
          almostBalancedLPBound n (d' n) := by
      calc
        samorodnitskyEps n (d' n) * (2 : ℝ) ^ (n - 1)
          ≤ samorodnitskyEps n (d' n) *
              (∑ k ∈ Finset.Icc (d' n) (n - d' n), (n.choose k : ℝ)) :=
              mul_le_mul_of_nonneg_left hcentral (samorodnitskyEps_nonneg n (d' n))
        _ ≤ ∑ k : Fin (n + 1), samorodnitskyPrimalVec n (d' n) k :=
              sum_samorodnitskyPrimalVec_ge (hd'_ge2 n) h2d'n
        _ ≤ almostBalancedLPBound n (d' n) :=
              le_almostBalancedLPBound_of_primalFeasible hfeas
    have hx_lt_half : krawtchoukSmallestRoot n (d' n) < (n : ℝ) / 2 :=
      krawtchoukSmallestRoot_lt_half (hd'_ge2 n) hd'_le_n
    have hx_ge_mrrw :
        (n : ℝ) / 2 - Real.sqrt (((d' n - 1 : ℕ) : ℝ) * ((n - d' n + 2 : ℕ) : ℝ)) ≤
          krawtchoukSmallestRoot n (d' n) :=
      krawtchoukSmallestRoot_ge_mrrw_lower (hd'_ge2 n) (by omega)
    have hm_le_flx : m n ≤ ⌊krawtchoukSmallestRoot n (d' n)⌋₊ :=
      Nat.floor_mono hx_ge_mrrw
    have hflx_le_half : ⌊krawtchoukSmallestRoot n (d' n)⌋₊ ≤ n / 2 := by
      have hlt_succ : ⌊krawtchoukSmallestRoot n (d' n)⌋₊ < n / 2 + 1 := by
        rw [Nat.floor_lt (krawtchoukSmallestRoot_pos (by have := hd'_ge2 n; omega) hd'_le_n).le]
        have hnat_le : (n : ℝ) ≤ (2 * (n / 2 + 1) : ℕ) := by
          exact_mod_cast (show n ≤ 2 * (n / 2 + 1) by omega)
        push_cast at hnat_le ⊢
        linarith
      omega
    have hch_m_le : (n.choose (m n) : ℝ) ≤ (n.choose ⌊krawtchoukSmallestRoot n (d' n)⌋₊ : ℝ) := by
      exact_mod_cast choose_le_choose_of_le_half hm_le_flx hflx_le_half
    have hch_m_pos : (0 : ℝ) < (n.choose (m n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hm_le_flx.trans (hflx_le_half.trans (Nat.div_le_self n 2))))
    have hch_d'_pos : (0 : ℝ) < (n.choose (d' n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hd'_le_n)
    have hpow_eq : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by
      have h1 : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn1]
      linarith
    have hsqrt_rew :
        Real.sqrt ((n.choose (m n) : ℝ) / ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) * (2 : ℝ) ^ n =
          Real.sqrt (((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ)) := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 :
          ((n.choose (m n) : ℝ) / ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) * ((2 : ℝ) ^ n) ^ 2 =
            ((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ) := by
        field_simp [hpos2.ne', hch_d'_pos.ne']
      calc
        Real.sqrt ((n.choose (m n) : ℝ) / ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) * (2 : ℝ) ^ n
          = Real.sqrt ((n.choose (m n) : ℝ) / ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) *
              Real.sqrt (((2 : ℝ) ^ n) ^ 2) := by rw [Real.sqrt_sq hpos2.le]
        _ = Real.sqrt (((n.choose (m n) : ℝ) / ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) *
              ((2 : ℝ) ^ n) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ)) := by
              rw [h1]
    have hbound2 :
        (1 / (8 * (n : ℝ))) *
            Real.sqrt (((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ)) ≤
          almostBalancedLPBound n ⌊δ * (n : ℝ)⌋₊ := by
      calc
        (1 / (8 * (n : ℝ))) *
            Real.sqrt (((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ))
          = (1 / (4 * (n : ℝ))) *
              (Real.sqrt ((n.choose (m n) : ℝ) / ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) *
                (2 : ℝ) ^ n) / 2 := by
              rw [hsqrt_rew]; ring
        _ ≤ (1 / (4 * (n : ℝ))) *
              (Real.sqrt ((n.choose ⌊krawtchoukSmallestRoot n (d' n)⌋₊ : ℝ) /
                ((2 : ℝ) ^ n * (n.choose (d' n) : ℝ))) * (2 : ℝ) ^ n) / 2 := by
              gcongr
        _ = samorodnitskyEps n (d' n) * (2 : ℝ) ^ (n - 1) := by
              rw [samorodnitskyEps_def, hpow_eq]; ring
        _ ≤ almostBalancedLPBound n (d' n) := hbound1
        _ ≤ almostBalancedLPBound n ⌊δ * (n : ℝ)⌋₊ := hanti
    have h_lhs_pos :
        0 < (1 / (8 * (n : ℝ))) *
          Real.sqrt (((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ)) := by
      positivity
    have hlog_step := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h_lhs_pos hbound2
    have hlog_id :
        Real.logb 2 ((1 / (8 * (n : ℝ))) *
          Real.sqrt (((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ))) / (n : ℝ) =
          u n := by
      have h8n_pos : (0 : ℝ) < 8 * (n : ℝ) := by positivity
      have hquot_pos :
          0 < ((n.choose (m n) : ℝ) * (2 : ℝ) ^ n) / (n.choose (d' n) : ℝ) := by positivity
      rw [one_div, Real.logb_mul (inv_ne_zero h8n_pos.ne') (Real.sqrt_ne_zero'.mpr hquot_pos),
        Real.logb_inv, Real.sqrt_eq_rpow,
        Real.logb_rpow_eq_mul_logb_of_pos hquot_pos,
        Real.logb_div (mul_ne_zero hch_m_pos.ne' (by positivity)) hch_d'_pos.ne',
        Real.logb_mul hch_m_pos.ne' (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      dsimp [u]
      field_simp [hn_pos.ne']
      ring
    rw [← hlog_id]
    exact div_le_div_of_nonneg_right hlog_step hn_pos.le
  rw [almostBalancedLPRate_def, ← hu_tendsto.limsup_eq]
  refine limsup_le_limsup hev_le hu_tendsto.isCoboundedUnder_le ?_
  refine Filter.isBoundedUnder_of_eventually_le (a := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hLP_pos : (0 : ℝ) < almostBalancedLPBound n ⌊δ * n⌋₊ :=
    lt_of_lt_of_le zero_lt_one (one_le_almostBalancedLPBound n _)
  have hLP_le : almostBalancedLPBound n ⌊δ * n⌋₊ ≤ (2 : ℝ) ^ n := by
    rw [almostBalancedLPBound_def]
    refine csSup_le ⟨1, fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0,
      isAlmostBalancedLPPrimalFeasible_single_zero n _, by simp⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact TauCeti.sum_le_pow_of_isHammingLPFeasible ha.toIsHammingLPFeasible
  have hlog : Real.logb 2 (almostBalancedLPBound n ⌊δ * n⌋₊) ≤ n := by
    calc
      Real.logb 2 (almostBalancedLPBound n ⌊δ * n⌋₊)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) hLP_pos hLP_le
      _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact (div_le_one hn_pos).mpr hlog

end AsymptoticLowerBound

end Papers.arxiv_2107_07672
