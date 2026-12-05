module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Iosevich, Gail Jardine, Brian
   McDonald, "Cycles of arbitrary length in distance graphs on $\mathbb{F}_q^d$",
   arXiv:2101.00748, https://arxiv.org/abs/2101.00748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00748.Defs

import Mathlib.NumberTheory.PrimesCongruentOne
import Papers.arxiv_2101_00748.CycleAsymptotics
import Papers.arxiv_2101_00748.DegenCycles
import Papers.arxiv_2101_00748.TreeCounting
import Papers.arxiv_2101_00748.TreePruning

/-!
# Non-Degenerate Cycle Asymptotics and Cycle Existence over $F^d$

Asymptotic estimates and existence theorems for non-degenerate (vertex-injective) `n`-cycles
`nondegDistCycleCount` and `nondegProdCycleCount` (, `main.tex:199-223`,
`901-935`) in `arXiv:2101.00748v1`:

- `abs_nondegDistCycleCount_sub_le` & `abs_nondegProdCycleCount_sub_le`:
  $\left|\mathcal{N}_n^* - |E|^n / |F|^n\right| \le
  (|E|^n / |F|^n)\left(K_n |F|^{-(n/2 - 1)\delta} + 2n |F|^{-2/(n-1)} +
  c_n |F|^{-(d-3)/2 - \varepsilon}\right)$ for all `2 ≤ d`, `4 ≤ n`,
  `0 < δ < 1 / (2 ⌊n/2⌋^2)`, and sufficiently large `|F|` (with `ringChar F ≠ 2` for `dist`).
- `exists_nondegDistCycle_of_threshold` & `exists_nondegProdCycle_of_threshold`:
  for `3 ≤ d`, existence of non-degenerate `n`-cycle tuples and `SimpleGraph.Walk.IsCycle`
  walks in `distGraph E t` and `prodSimpleGraph E t`.
- `joint_nonvacuity_witness`: explicit finite-field witness `ZMod p` jointly satisfying
  , , , ,
  , and `IsCycle` existence for `n = 4, 5` at `d = 3`, `t = 1`.

All public declarations live in `namespace Papers.arxiv_2101_00748` without `[DecidableEq F]`.

## Main declarations

- **Non-degenerate cycle asymptotics**:
  `abs_nondegDistCycleCount_sub_le`, `abs_nondegProdCycleCount_sub_le`.
- **Existence of non-degenerate `n`-cycles (`3 ≤ d`)**:
  `exists_nondegDistCycle_of_threshold`, `exists_nondegProdCycle_of_threshold`.
- **Joint non-vacuity witness**: `joint_nonvacuity_witness`.

## Source correspondence (`main.tex`, `arXiv:2101.00748v1`)

- Section 1 & Section 4 (, `main.tex:196-223, 901-935`):
  `abs_nondegDistCycleCount_sub_le`, `abs_nondegProdCycleCount_sub_le`,
  `exists_nondegDistCycle_of_threshold`, `exists_nondegProdCycle_of_threshold`.

## Formalization notes

See `Errata.lean` and `README.md` (`## Formalization Notes`) for counterexamples establishing the
necessity of `ringChar F ≠ 2` for algebraic distance graphs and `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)` in
.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

section NonDegenerateHelpers

private lemma exists_nat_rpow_neg_le_nd {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → (q : ℝ) ^ (-r) ≤ c := by
  have hc_pos : 0 < c⁻¹ := inv_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((c⁻¹) ^ r⁻¹)
  refine ⟨max N 2, le_max_right _ _, fun q hq ↦ ?_⟩
  have hNq : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_left N 2).trans hq
  have hgt : (c⁻¹) ^ r⁻¹ < (q : ℝ) := hN.trans_le hNq
  have hq_pos : 0 < (q : ℝ) := lt_trans (Real.rpow_pos_of_pos hc_pos _) hgt
  have hpow : c⁻¹ ≤ (q : ℝ) ^ r := by
    calc c⁻¹ = ((c⁻¹) ^ r⁻¹) ^ r := by
          rw [← Real.rpow_mul hc_pos.le, inv_mul_cancel₀ hr.ne', Real.rpow_one]
      _ ≤ (q : ℝ) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hgt.le hr.le
  rw [Real.rpow_neg hq_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hq_pos r)]
  calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ ≤ c * (q : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow hc.le

private lemma epsExp_gt_two_div_nd {n : ℕ} (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) :
    2 / ((n : ℝ) - 1) < epsExp n δ := by
  rw [epsExp_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [show (k + k) / 2 = k by omega, show (k + k : ℕ) = 2 * k by omega]
    have h1 : 1 - ((k : ℝ) - 2) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) := by
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : 2 / (((2 * k : ℕ) : ℝ) - 1) < 1 / ((k : ℝ) - 1) := by
      push_cast; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [show (2 * k + 1) / 2 = k by omega]
    have h1 : 1 - (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) = 2 / (2 * (k : ℝ) - 1) := by
      have : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : 2 / (((2 * k + 1 : ℕ) : ℝ) - 1) < 2 / (2 * (k : ℝ) - 1) := by
      push_cast; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith

private lemma pruning_slack_and_pow_diff {q M M' : ℝ} {d n : ℕ} {δ : ℝ}
    (hq1 : 1 ≤ q) (hn : 4 ≤ n) (hδ0 : 0 < δ)
    (hE : q ^ sizeThresholdExp d n δ ≤ M)
    (hM'0 : 0 ≤ M') (hM'M : M' ≤ M)
    (hdiff : M - M' ≤ q ^ (d + 1) / M) :
    (1 - q ^ (-epsExp n δ)) * M ≤ M' ∧
      M ^ n / q ^ n - M' ^ n / q ^ n ≤
        (M ^ n / q ^ n) * (2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1)))) := by
  have hq_pos : 0 < q := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  have hqm2 : q ^ (d + 1) / M ^ 2 ≤ q ^ (-epsExp n δ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
    have hpow2 : q ^ ((d : ℝ) + 1 + epsExp n δ) ≤ M ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hE 2
      rwa [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq_pos.le,
        sizeThresholdExp_eq_add_half_epsExp,
        show (((d : ℝ) + 1 + epsExp n δ) / 2) * ((2 : ℕ) : ℝ) =
          (d : ℝ) + 1 + epsExp n δ by push_cast; ring] at h2
    calc q ^ (d + 1)
        = q ^ (-epsExp n δ) * q ^ ((d : ℝ) + 1 + epsExp n δ) := by
          rw [← Real.rpow_natCast q (d + 1), ← Real.rpow_add hq_pos]; push_cast; congr 1; ring
      _ ≤ q ^ (-epsExp n δ) * M ^ 2 := by gcongr
  have hsub : M - M' ≤ q ^ (-epsExp n δ) * M := calc
    M - M' ≤ q ^ (d + 1) / M := hdiff
    _ = (q ^ (d + 1) / M ^ 2) * M := by field_simp [hM_pos.ne']
    _ ≤ q ^ (-epsExp n δ) * M := mul_le_mul_of_nonneg_right hqm2 hM_pos.le
  refine ⟨by linarith, ?_⟩
  have hpow_sub : M ^ n - M' ^ n ≤ (n : ℝ) * M ^ (n - 1) * (M - M') := by
    have hid : M ^ n - M' ^ n = (M - M') * ∑ i ∈ Finset.range n, M ^ i * M' ^ (n - 1 - i) := by
      rw [mul_comm]; exact (geom_sum₂_mul M M' n).symm
    have hsum_le : ∑ i ∈ Finset.range n, M ^ i * M' ^ (n - 1 - i) ≤
        ∑ _i ∈ Finset.range n, M ^ (n - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      calc M ^ i * M' ^ (n - 1 - i) ≤ M ^ i * M ^ (n - 1 - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM'0 hM'M _) (pow_nonneg hM_pos.le _)
        _ = M ^ (i + (n - 1 - i)) := (pow_add M _ _).symm
        _ = M ^ (n - 1) := by rw [show i + (n - 1 - i) = n - 1 by omega]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    calc M ^ n - M' ^ n
        = (M - M') * ∑ i ∈ Finset.range n, M ^ i * M' ^ (n - 1 - i) := hid
      _ ≤ (M - M') * ((n : ℝ) * M ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hM'M)
      _ = (n : ℝ) * M ^ (n - 1) * (M - M') := by ring
  have heps : q ^ (-epsExp n δ) ≤ q ^ (-(2 / ((n : ℝ) - 1))) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [epsExp_gt_two_div_nd hn hδ0])
  have hMn : M ^ n = M ^ (n - 1) * M := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc M ^ n / q ^ n - M' ^ n / q ^ n
      = (M ^ n - M' ^ n) / q ^ n := by ring
    _ ≤ ((n : ℝ) * M ^ (n - 1) * (M - M')) / q ^ n := by gcongr
    _ ≤ ((n : ℝ) * M ^ (n - 1) * (q ^ (-epsExp n δ) * M)) / q ^ n := by gcongr
    _ = (M ^ n / q ^ n) * ((n : ℝ) * q ^ (-epsExp n δ)) := by rw [hMn]; ring
    _ ≤ (M ^ n / q ^ n) * (2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (n : ℝ) * q ^ (-epsExp n δ)
            ≤ (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) := by gcongr
          _ ≤ 2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) := by
              have hnn : 0 ≤ (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) := by positivity
              linarith

private lemma abs_nondeg_sub_le_core {q M M' N_E N_E' C_E C_E' D_E' : ℝ}
    {d n : ℕ} {δ : ℝ}
    (hq1 : 1 ≤ q) (hn : 4 ≤ n) (hδ0 : 0 < δ)
    (hE : q ^ sizeThresholdExp d n δ ≤ M)
    (hM'0 : 0 ≤ M') (hM'M : M' ≤ M) (hdiff : M - M' ≤ q ^ (d + 1) / M)
    (hN_le_C : N_E ≤ C_E) (hN_mono : N_E' ≤ N_E) (hpart : N_E' + D_E' = C_E')
    (hcor : |C_E - M ^ n / q ^ n| ≤
      cycleErrConst n * (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ)))
    (hnear : |C_E' - M' ^ n / q ^ n| ≤
      (cycleErrConst n - 1) * (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ)))
    (hdegen : D_E' ≤ (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ))) :
    |N_E - M ^ n / q ^ n| ≤
      (M ^ n / q ^ n) *
        (cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ)) +
          2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) +
          degenTreeConst n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ)) := by
  have hq_pos : 0 < q := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  have hp := (pruning_slack_and_pow_diff hq1 hn hδ0 hE hM'0 hM'M hdiff).2
  have h2n_nn : 0 ≤ (M ^ n / q ^ n) * (2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1)))) := by positivity
  have hcn_nn : 0 ≤ (M ^ n / q ^ n) *
      (degenTreeConst n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ)) := by
    have := (degenTreeConst_pos (by omega : 2 ≤ n)).le
    positivity
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := (abs_le.mp hnear).1
    have hlow : M ^ n / q ^ n - N_E ≤
        (M ^ n / q ^ n - M' ^ n / q ^ n) + (M' ^ n / q ^ n - C_E') + D_E' := by linarith
    have hsub1 : M' ^ n / q ^ n - C_E' ≤
        (cycleErrConst n - 1) * (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by linarith
    have hsum : M ^ n / q ^ n - N_E ≤
        (M ^ n / q ^ n) *
          (cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ)) +
            2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1)))) := by linarith
    linarith
  · have h2 := (abs_le.mp hcor).2
    have hup : N_E - M ^ n / q ^ n ≤
        (M ^ n / q ^ n) * (cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ))) := by linarith
    linarith

end NonDegenerateHelpers

section NonDegenerateTheorems

/-- **Non-degenerate distance-cycle asymptotic (, `main.tex:199-223`)**:
for `n ≥ 4`, `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)`, `d ≥ 2`, `ringChar F ≠ 2`, `t ≠ 0`, sufficiently large
`|F|`, and `|E| ≥ |F| ^ sizeThresholdExp d n δ`,
`|(nondegDistCycleCount E t n : ℝ) - |E|^n / |F|^n|` is bounded by
`(|E|^n / |F|^n) * (cycleErrConst n * |F|^(-((n/2 - 1) * δ)) + 2n * |F|^(-2/(n-1))`
`+ degenTreeConst n * |F|^(-(d-3)/2 - epsExp n δ))`. -/
theorem abs_nondegDistCycleCount_sub_le (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        |(nondegDistCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (cycleErrConst n * (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) +
              2 * (n : ℝ) * (Fintype.card F : ℝ) ^ (-(2 / ((n : ℝ) - 1))) +
              degenTreeConst n *
                (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ)) := by
  obtain ⟨Q₁, hQ₁⟩ := abs_distCycleCount_sub_le_cor n hn δ hδ0 hδ1
  obtain ⟨Q₂, hQ₂⟩ := abs_distCycleCount_sub_le_near n hn δ hδ0 hδ1
  obtain ⟨Q₃, hQ₃⟩ := degenDistCycleCount_pruned3_le n hn δ hδ0 hδ1
  refine ⟨max Q₁ (max Q₂ Q₃), fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hM_pos : 0 < (E.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  let E' := prunedDistSet E t 3
  have hE'E : E' ⊆ E := prunedDistSet_subset E t 3
  have hdiff := card_sub_prunedDistSet3_le hchar (by omega) ht E hM_pos
  have hE'M : (E'.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card hE'E
  have hslack := (pruning_slack_and_pow_diff hq1 hn hδ0 hE (Nat.cast_nonneg _) hE'M hdiff).1
  have hcor := hQ₁ hd hchar ((le_max_left _ _).trans hq) ht E hE
  have hnear := hQ₂ hd hchar ((le_max_left _ _).trans ((le_max_right _ _).trans hq)) ht E'
    (E.card : ℝ) hE hslack hE'M
  have hdegen := hQ₃ hd hchar ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) ht E hE
  exact abs_nondeg_sub_le_core hq1 hn hδ0 hE (Nat.cast_nonneg _) hE'M hdiff
    (N_E' := (nondegDistCycleCount E' t n : ℝ)) (C_E' := (distCycleCount E' t n : ℝ))
    (by exact_mod_cast nondegDistCycleCount_le_distCycleCount E t n)
    (by exact_mod_cast nondegDistCycleCount_mono hE'E t n)
    (by exact_mod_cast nondegDistCycleCount_add_degenDistCycleCount E' t n)
    hcor hnear hdegen

/-- **Non-degenerate dot-product-cycle asymptotic (, `main.tex:199-223`)**:
for `n ≥ 4`, `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)`, `d ≥ 2`, `t ≠ 0`, sufficiently large `|F|`, and
`|E| ≥ |F| ^ sizeThresholdExp d n δ`,
`|(nondegProdCycleCount E t n : ℝ) - |E|^n / |F|^n|` is bounded by
`(|E|^n / |F|^n) * (cycleErrConst n * |F|^(-((n/2 - 1) * δ)) + 2n * |F|^(-2/(n-1))`
`+ degenTreeConst n * |F|^(-(d-3)/2 - epsExp n δ))`. -/
theorem abs_nondegProdCycleCount_sub_le (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        |(nondegProdCycleCount E t n : ℝ) - (E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n| ≤
          ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (cycleErrConst n * (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) +
              2 * (n : ℝ) * (Fintype.card F : ℝ) ^ (-(2 / ((n : ℝ) - 1))) +
              degenTreeConst n *
                (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ)) := by
  obtain ⟨Q₁, hQ₁⟩ := abs_prodCycleCount_sub_le_cor n hn δ hδ0 hδ1
  obtain ⟨Q₂, hQ₂⟩ := abs_prodCycleCount_sub_le_near n hn δ hδ0 hδ1
  obtain ⟨Q₃, hQ₃⟩ := degenProdCycleCount_pruned3_le n hn δ hδ0 hδ1
  refine ⟨max Q₁ (max Q₂ Q₃), fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hM_pos : 0 < (E.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  let E' := prunedProdSet E t 3
  have hE'E : E' ⊆ E := prunedProdSet_subset E t 3
  have hdiff := card_sub_prunedProdSet3_le ht E hM_pos
  have hE'M : (E'.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card hE'E
  have hslack := (pruning_slack_and_pow_diff hq1 hn hδ0 hE (Nat.cast_nonneg _) hE'M hdiff).1
  have hcor := hQ₁ hd ((le_max_left _ _).trans hq) ht E hE
  have hnear := hQ₂ hd ((le_max_left _ _).trans ((le_max_right _ _).trans hq)) ht E'
    (E.card : ℝ) hE hslack hE'M
  have hdegen := hQ₃ hd ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) ht E hE
  exact abs_nondeg_sub_le_core hq1 hn hδ0 hE (Nat.cast_nonneg _) hE'M hdiff
    (N_E' := (nondegProdCycleCount E' t n : ℝ)) (C_E' := (prodCycleCount E' t n : ℝ))
    (by exact_mod_cast nondegProdCycleCount_le_prodCycleCount E t n)
    (by exact_mod_cast nondegProdCycleCount_mono hE'E t n)
    (by exact_mod_cast nondegProdCycleCount_add_degenProdCycleCount E' t n)
    hcor hnear hdegen

private lemma nondeg_pos_of_asymp {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) {δ q M N_E : ℝ}
    (hq1 : 1 ≤ q) (hE : q ^ sizeThresholdExp d n δ ≤ M)
    (h1 : cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ)) ≤ 1 / 4)
    (h2 : 2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) ≤ 1 / 4)
    (h3 : degenTreeConst n * q ^ (-epsExp n δ) ≤ 1 / 4)
    (hN : |N_E - M ^ n / q ^ n| ≤
      (M ^ n / q ^ n) *
        (cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ)) +
          2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) +
          degenTreeConst n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ))) :
    0 < N_E := by
  have hq_pos : 0 < q := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  have hmain_pos : 0 < M ^ n / q ^ n := div_pos (pow_pos hM_pos n) (pow_pos hq_pos n)
  have hcn_pos : 0 ≤ degenTreeConst n := (degenTreeConst_pos (by omega : 2 ≤ n)).le
  have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrpow : q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ) ≤ q ^ (-epsExp n δ) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have h3' : degenTreeConst n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hrpow hcn_pos).trans h3
  have herr : cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ)) +
      2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) +
      degenTreeConst n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ) ≤ 3 / 4 := by linarith
  have hlow := (abs_le.mp hN).1
  have hmul : (M ^ n / q ^ n) *
      (cycleErrConst n * q ^ (-(((n : ℝ) / 2 - 1) * δ)) +
        2 * (n : ℝ) * q ^ (-(2 / ((n : ℝ) - 1))) +
        degenTreeConst n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ)) ≤
      (M ^ n / q ^ n) * (3 / 4) := mul_le_mul_of_nonneg_left herr hmain_pos.le
  linarith

/-- **Existence of non-degenerate distance `n`-cycles (`3 ≤ d`, `main.tex:930-935`)**:
under the hypotheses of `abs_nondegDistCycleCount_sub_le` with `3 ≤ d` and sufficiently large `|F|`,
`nondegDistCycleCount E t n > 0`, yielding both an injective distance `n`-cycle tuple and a
`SimpleGraph.Walk.IsCycle` of length `n` in `distGraph E t`. -/
theorem exists_nondegDistCycle_of_threshold (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 3 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        0 < nondegDistCycleCount E t n ∧
          (∃ x : Fin n → Fin d → F, IsDistCycleTuple E t n x ∧ Function.Injective x) ∧
          (∃ u : ↥E, ∃ w : (distGraph E t).Walk u u, w.length = n ∧ w.IsCycle) := by
  obtain ⟨Q₀, hQ₀⟩ := abs_nondegDistCycleCount_sub_le n hn δ hδ0 hδ1
  have hr1 : 0 < ((n : ℝ) / 2 - 1) * δ := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) hδ0
  have hr2 : 0 < 2 / ((n : ℝ) - 1) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos zero_lt_two (by linarith)
  have hr3 : 0 < epsExp n δ := lt_trans hr2 (epsExp_gt_two_div_nd hn hδ0)
  obtain ⟨Q₁, _, hQ₁⟩ := exists_nat_rpow_neg_le_nd hr1
    (show (0 : ℝ) < (1 / 4 : ℝ) / cycleErrConst n from
      div_pos (by norm_num) (cycleErrConst_pos n))
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le_nd hr2
    (show (0 : ℝ) < (1 / 4 : ℝ) / (2 * (n : ℝ)) by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos (by norm_num) (by linarith))
  obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le_nd hr3
    (show (0 : ℝ) < (1 / 4 : ℝ) / degenTreeConst n from
      div_pos (by norm_num) (degenTreeConst_pos (by omega)))
  refine ⟨max Q₀ (max Q₁ (max Q₂ Q₃)), fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have h1 : cycleErrConst n * (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) ≤ 1 / 4 := by
    have hq' := hQ₁ (Fintype.card F) ((le_max_left _ _).trans ((le_max_right _ _).trans hq))
    exact (mul_le_mul_of_nonneg_left hq' (cycleErrConst_pos n).le).trans_eq
      (mul_div_cancel₀ _ (cycleErrConst_pos n).ne')
  have h2 : 2 * (n : ℝ) * (Fintype.card F : ℝ) ^ (-(2 / ((n : ℝ) - 1))) ≤ 1 / 4 := by
    have hq' := hQ₂ (Fintype.card F)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) :=
      mul_pos zero_lt_two (by exact_mod_cast (by omega : 0 < n))
    exact (mul_le_mul_of_nonneg_left hq' h2n_pos.le).trans_eq (mul_div_cancel₀ _ h2n_pos.ne')
  have h3 : degenTreeConst n * (Fintype.card F : ℝ) ^ (-epsExp n δ) ≤ 1 / 4 := by
    have hq' := hQ₃ (Fintype.card F)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
    have hcn_pos := degenTreeConst_pos (by omega : 2 ≤ n)
    exact (mul_le_mul_of_nonneg_left hq' hcn_pos.le).trans_eq (mul_div_cancel₀ _ hcn_pos.ne')
  have hposR : 0 < (nondegDistCycleCount E t n : ℝ) :=
    nondeg_pos_of_asymp hn hd hq1 hE h1 h2 h3
      (hQ₀ (by omega) hchar ((le_max_left _ _).trans hq) ht E hE)
  have hpos : 0 < nondegDistCycleCount E t n := Nat.cast_pos.mp hposR
  have hex : ∃ x : Fin n → Fin d → F, IsDistCycleTuple E t n x ∧ Function.Injective x := by
    have hne : {x : Fin n → Fin d → F | IsDistCycleTuple E t n x ∧ Function.Injective x}.Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by simpa only [← nondegDistCycleCount_def] using hpos)
    exact hne
  have hwalk : ∃ u : ↥E, ∃ w : (distGraph E t).Walk u u, w.length = n ∧ w.IsCycle := by
    have hcard :
        0 < Nat.card (Σ u : ↥E, {w : (distGraph E t).Walk u u // w.length = n ∧ w.IsCycle}) := by
      rwa [← nondegDistCycleCount_eq_natCard_isCycle (by omega)]
    obtain ⟨u, w, hw⟩ := (Nat.card_pos_iff.mp hcard).1
    exact ⟨u, w, hw.1, hw.2⟩
  exact ⟨hpos, hex, hwalk⟩

/-- **Existence of non-degenerate dot-product `n`-cycles (`3 ≤ d`, `main.tex:930-935`)**:
under the hypotheses of `abs_nondegProdCycleCount_sub_le` with `3 ≤ d` and sufficiently large
`|F|`, `nondegProdCycleCount E t n > 0`, yielding both an injective dot-product `n`-cycle tuple
and a `SimpleGraph.Walk.IsCycle` of length `n` in `prodSimpleGraph E t`. -/
theorem exists_nondegProdCycle_of_threshold (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 3 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        0 < nondegProdCycleCount E t n ∧
          (∃ x : Fin n → Fin d → F, IsProdCycleTuple E t n x ∧ Function.Injective x) ∧
          (∃ u : ↥E, ∃ w : (prodSimpleGraph E t).Walk u u, w.length = n ∧ w.IsCycle) := by
  obtain ⟨Q₀, hQ₀⟩ := abs_nondegProdCycleCount_sub_le n hn δ hδ0 hδ1
  have hr1 : 0 < ((n : ℝ) / 2 - 1) * δ := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) hδ0
  have hr2 : 0 < 2 / ((n : ℝ) - 1) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos zero_lt_two (by linarith)
  have hr3 : 0 < epsExp n δ := lt_trans hr2 (epsExp_gt_two_div_nd hn hδ0)
  obtain ⟨Q₁, _, hQ₁⟩ := exists_nat_rpow_neg_le_nd hr1
    (show (0 : ℝ) < (1 / 4 : ℝ) / cycleErrConst n from
      div_pos (by norm_num) (cycleErrConst_pos n))
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le_nd hr2
    (show (0 : ℝ) < (1 / 4 : ℝ) / (2 * (n : ℝ)) by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos (by norm_num) (by linarith))
  obtain ⟨Q₃, _, hQ₃⟩ := exists_nat_rpow_neg_le_nd hr3
    (show (0 : ℝ) < (1 / 4 : ℝ) / degenTreeConst n from
      div_pos (by norm_num) (degenTreeConst_pos (by omega)))
  refine ⟨max Q₀ (max Q₁ (max Q₂ Q₃)), fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have h1 : cycleErrConst n * (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) ≤ 1 / 4 := by
    have hq' := hQ₁ (Fintype.card F) ((le_max_left _ _).trans ((le_max_right _ _).trans hq))
    exact (mul_le_mul_of_nonneg_left hq' (cycleErrConst_pos n).le).trans_eq
      (mul_div_cancel₀ _ (cycleErrConst_pos n).ne')
  have h2 : 2 * (n : ℝ) * (Fintype.card F : ℝ) ^ (-(2 / ((n : ℝ) - 1))) ≤ 1 / 4 := by
    have hq' := hQ₂ (Fintype.card F)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) :=
      mul_pos zero_lt_two (by exact_mod_cast (by omega : 0 < n))
    exact (mul_le_mul_of_nonneg_left hq' h2n_pos.le).trans_eq (mul_div_cancel₀ _ h2n_pos.ne')
  have h3 : degenTreeConst n * (Fintype.card F : ℝ) ^ (-epsExp n δ) ≤ 1 / 4 := by
    have hq' := hQ₃ (Fintype.card F)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq)))
    have hcn_pos := degenTreeConst_pos (by omega : 2 ≤ n)
    exact (mul_le_mul_of_nonneg_left hq' hcn_pos.le).trans_eq (mul_div_cancel₀ _ hcn_pos.ne')
  have hposR : 0 < (nondegProdCycleCount E t n : ℝ) :=
    nondeg_pos_of_asymp hn hd hq1 hE h1 h2 h3
      (hQ₀ (by omega) ((le_max_left _ _).trans hq) ht E hE)
  have hpos : 0 < nondegProdCycleCount E t n := Nat.cast_pos.mp hposR
  have hex : ∃ x : Fin n → Fin d → F, IsProdCycleTuple E t n x ∧ Function.Injective x := by
    have hne : {x : Fin n → Fin d → F | IsProdCycleTuple E t n x ∧ Function.Injective x}.Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by simpa only [← nondegProdCycleCount_def] using hpos)
    exact hne
  have hwalk : ∃ u : ↥E, ∃ w : (prodSimpleGraph E t).Walk u u, w.length = n ∧ w.IsCycle := by
    have hcard :
        0 < Nat.card
          (Σ u : ↥E, {w : (prodSimpleGraph E t).Walk u u // w.length = n ∧ w.IsCycle}) := by
      rwa [← nondegProdCycleCount_eq_natCard_isCycle (by omega)]
    obtain ⟨u, w, hw⟩ := (Nat.card_pos_iff.mp hcard).1
    exact ⟨u, w, hw.1, hw.2⟩
  exact ⟨hpos, hex, hwalk⟩

/-- **Joint non-vacuity witness**: there exists a concrete finite prime field `ZMod p`
(`p.Prime`, `ringChar (ZMod p) ≠ 2`), `d = 3`, `t = 1 ≠ 0`, `δ = 1 / 16`, and `E = Finset.univ`
that simultaneously satisfies all hypotheses of , ,
, , and , and admits
non-degenerate `4`-cycles and `5`-cycles (`SimpleGraph.Walk.IsCycle`) in both `distGraph E 1`
and `prodSimpleGraph E 1`. -/
theorem joint_nonvacuity_witness :
    ∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (Fin 3 → ZMod p)),
      ringChar (ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ 0 ∧
      (∀ n ∈ ({4, 5} : Finset ℕ),
        12 * (Fintype.card (ZMod p) : ℝ) ^ gammaExp 3 +
          8 * (Fintype.card (ZMod p) : ℝ) ^ (3 + 2) / (E.card : ℝ) ^ 2 +
          (24 + 12 * ((n / 2 : ℕ) : ℝ)) *
            (Fintype.card (ZMod p) : ℝ) ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) ∧
      (∀ n ∈ ({4, 5} : Finset ℕ),
        (Fintype.card (ZMod p) : ℝ) ^ sizeThresholdExp 3 n (1 / 16) ≤ (E.card : ℝ) ∧
        0 < nondegDistCycleCount E (1 : ZMod p) n ∧
        0 < nondegProdCycleCount E (1 : ZMod p) n ∧
        (∃ u : ↥E, ∃ w : (distGraph E (1 : ZMod p)).Walk u u, w.length = n ∧ w.IsCycle) ∧
        (∃ u : ↥E, ∃ w : (prodSimpleGraph E (1 : ZMod p)).Walk u u, w.length = n ∧ w.IsCycle)) := by
  have hδ4 : (1 / 16 : ℝ) < 1 / (2 * ((4 / 2 : ℕ) : ℝ) ^ 2) := by norm_num
  have hδ5 : (1 / 16 : ℝ) < 1 / (2 * ((5 / 2 : ℕ) : ℝ) ^ 2) := by norm_num
  obtain ⟨Q₁, hQ₁⟩ := exists_nondegDistCycle_of_threshold 4 le_rfl (1 / 16) (by norm_num) hδ4
  obtain ⟨Q₂, hQ₂⟩ := exists_nondegProdCycle_of_threshold 4 le_rfl (1 / 16) (by norm_num) hδ4
  obtain ⟨Q₃, hQ₃⟩ := exists_nondegDistCycle_of_threshold 5 (by decide) (1 / 16) (by norm_num) hδ5
  obtain ⟨Q₄, hQ₄⟩ := exists_nondegProdCycle_of_threshold 5 (by decide) (1 / 16) (by norm_num) hδ5
  let P₀ : ℕ := max 10000 (max Q₁ (max Q₂ (max Q₃ Q₄)))
  obtain ⟨p, hp, hgt, _⟩ := Nat.exists_prime_gt_modEq_one P₀ (by decide : 4 ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : P₀ ≤ p := hgt.le
  have hp10000 : 10000 ≤ p := (le_max_left _ _).trans hp_ge
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  let E : Finset (Fin 3 → ZMod p) := Finset.univ
  have hcardE : (E.card : ℝ) = (p : ℝ) ^ 3 := by
    simp [E, Fintype.card_fin, ZMod.card]
  have hcardF : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by simp [ZMod.card]
  have hp_r : (10000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10000
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hexp4 : sizeThresholdExp 3 4 (1 / 16) = 81 / 32 := by
    rw [sizeThresholdExp_def]; simp [show Even 4 by decide]; norm_num
  have hexp5 : sizeThresholdExp 3 5 (1 / 16) = 227 / 96 := by
    rw [sizeThresholdExp_def]; simp [show ¬Even 5 by decide]; norm_num
  have hthr4 : (p : ℝ) ^ sizeThresholdExp 3 4 (1 / 16) ≤ (E.card : ℝ) := by
    rw [hcardE, hexp4, show (p : ℝ) ^ 3 = (p : ℝ) ^ (3 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hthr5 : (p : ℝ) ^ sizeThresholdExp 3 5 (1 / 16) ≤ (E.card : ℝ) := by
    rw [hcardE, hexp5, show (p : ℝ) ^ 3 = (p : ℝ) ^ (3 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine ⟨p, ‹_›, E, hchar, one_ne_zero, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hsqrt : (100 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := by linarith
    have hgam3 : gammaExp 3 = -(1 / 2 : ℝ) := by
      rw [gammaExp_of_three_le le_rfl]; norm_num
    have hgam : (p : ℝ) ^ gammaExp 3 = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [hgam3, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]
    have h12 : 12 * (p : ℝ) ^ gammaExp 3 ≤ 1 / 2 := by
      rw [hgam, ← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
    have hpow2 : (p : ℝ) ^ (((3 : ℝ) + 1) / 2) = (p : ℝ) ^ 2 := by
      rw [show ((3 : ℝ) + 1) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
    have hrem_simp : 8 * (p : ℝ) ^ (3 + 2) / ((p : ℝ) ^ 3) ^ 2 +
        (24 + 12 * ((n / 2 : ℕ) : ℝ)) * (p : ℝ) ^ 2 / (p : ℝ) ^ 3 =
        (32 + 12 * ((n / 2 : ℕ) : ℝ)) / (p : ℝ) := by
      field_simp [hp_pos.ne']; ring
    have hn_le : ((n / 2 : ℕ) : ℝ) ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> norm_num
    have hrem : (32 + 12 * ((n / 2 : ℕ) : ℝ)) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp_pos]; linarith
    rw [hcardF, hcardE, hpow2]; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · obtain ⟨hd1, _, hd2⟩ := hQ₁ le_rfl hchar
        (by rw [ZMod.card]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hp_ge))
        one_ne_zero E (by rwa [hcardF])
      obtain ⟨hp1, _, hp2⟩ := hQ₂ le_rfl
        (by rw [ZMod.card]; exact (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hp_ge)))
        one_ne_zero E (by rwa [hcardF])
      exact ⟨by rwa [hcardF], hd1, hp1, hd2, hp2⟩
    · obtain ⟨hd1, _, hd2⟩ := hQ₃ le_rfl hchar
        (by rw [ZMod.card]; exact (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hp_ge))))
        one_ne_zero E (by rwa [hcardF])
      obtain ⟨hp1, _, hp2⟩ := hQ₄ le_rfl
        (by rw [ZMod.card]; exact (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hp_ge))))
        one_ne_zero E (by rwa [hcardF])
      exact ⟨by rwa [hcardF], hd1, hp1, hd2, hp2⟩

end NonDegenerateTheorems

end Papers.arxiv_2101_00748
