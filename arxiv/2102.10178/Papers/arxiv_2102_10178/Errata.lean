module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.GaussianSK
public import Papers.arxiv_2102_10178.OverlapFixedPoint

import Papers.arxiv_2102_10178.ConditionalIdentities

/-!
# Source Discrepancy Counterexamples for the SK TAP Equations Paper

Formal counterexamples demonstrating why the off-diagonal condition `i ≠ j` is required in two
statements of `main.tex` (`arXiv:2102.10178`):

1. `Papers.arxiv_2102_10178.errata_lm_hTAP2_false_without_ne`: without the off-diagonal condition
   `i ≠ j`, the hierarchical two-point TAP bound fails at `t = 0`, `h = 0`, `i = j`, and
   `N = ⌈C⌉₊ + 2 ≥ 2` (the left-hand side equals `1`, whereas `C / N ^ (1 + ε / 2) < 1`).
2. `Papers.arxiv_2102_10178.errata_prop_mij2norm_false_without_ne`: without `i ≠ j`, the two-point
   second moment asymptotic fails at `t = 0`, `h = 0`, `i = j`, and `N = ⌈C⌉₊ + 2 ≥ 2` (the
   left-hand side equals `1` while the asymptotic main term vanishes).

## Main declarations

- `Papers.arxiv_2102_10178.errata_lm_hTAP2_false_without_ne`
- `Papers.arxiv_2102_10178.errata_prop_mij2norm_false_without_ne`

## Source correspondence

In `main.tex` (`arXiv:2102.10178`):
- Section 4 (`lm:hTAP2`, lines 517–519): `errata_lm_hTAP2_false_without_ne`.
- Section 1 (`prop:mij2norm`, lines 220–223): `errata_prop_mij2norm_false_without_ne`.

## Formalization Notes

Both theorems in this module are formal counterexamples to the un-repaired source statements
missing `i ≠ j`; the repaired statements
(`exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le` and
`exists_eps_forall_skTwoPt_sq_integral_asymptotic`) include `i ≠ j`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory

section Helpers

private lemma skScaledMatrix_zero_eq {N : ℕ} (w : SKBond N → ℝ) :
    skScaledMatrix (fun _ ↦ 0) w = 0 := by
  ext a b
  rw [skScaledMatrix_def]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [skSymMatrix_lt _ hab]
  · simp [skSymMatrix_self]
  · simp [skSymMatrix_gt _ hba]

private lemma skZeroRow_zero {N : ℕ} (i : Fin N) :
    skZeroRow (0 : Fin N → Fin N → ℝ) i = 0 := by
  ext a b
  rw [skZeroRow_def]
  split_ifs <;> rfl

private lemma skTwoPt_zero_zero_self {N : ℕ} (τ : Fin N → Bool) (i : Fin N) :
    skTwoPt (0 : Fin N → Fin N → ℝ) 0 ∅ ∅ τ i i = 1 := by
  have hmag : skMag (0 : Fin N → Fin N → ℝ) 0 ∅ ∅ τ i = 0 := by
    rw [← skZeroRow_zero i,
      skMag_zeroRow_self 0 0 (Finset.notMem_empty i) (Finset.notMem_empty i) τ,
      Real.tanh_zero]
  rw [skTwoPt_self, hmag]
  ring

private lemma div_rpow_lt_one_ceil_add_two {C α : ℝ} (hC : 0 < C) (hα : 1 ≤ α) :
    C / ((Nat.ceil C + 2 : ℕ) : ℝ) ^ α < 1 := by
  have hN1 : (1 : ℝ) ≤ ((Nat.ceil C + 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_pos (Nat.ceil C + 1))
  have hNpos : (0 : ℝ) < ((Nat.ceil C + 2 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hCN : C < ((Nat.ceil C + 2 : ℕ) : ℝ) := by
    have hceil : C ≤ Nat.ceil C := Nat.le_ceil C
    push_cast
    linarith
  have hpow : ((Nat.ceil C + 2 : ℕ) : ℝ) ≤ ((Nat.ceil C + 2 : ℕ) : ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 hα
  have hdiv1 : C / ((Nat.ceil C + 2 : ℕ) : ℝ) ^ α ≤ C / ((Nat.ceil C + 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hC.le hNpos hpow
  have hdiv2 : C / ((Nat.ceil C + 2 : ℕ) : ℝ) < 1 := (div_lt_one hNpos).mpr hCN
  exact lt_of_le_of_lt hdiv1 hdiv2

end Helpers

section Errata

/-- Without the off-diagonal condition `i ≠ j`, the hierarchical two-point TAP bound fails for
every `ε > 0`, already at `2 ≤ N`, `t = 0`, `h = 0`, and `i = j`. -/
theorem errata_lm_hTAP2_false_without_ne {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (i j : Fin N),
      ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ ∅ (fun _ ↦ true) i j -
        (1 - skMag (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ ∅ (fun _ ↦ true) i ^ 2) *
          ∑ k ∈ Finset.univ.erase i, skScaledMatrix (fun _ ↦ 0) w i k *
            skTwoPt (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ {i} (fun _ ↦ true) k j) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  rintro ⟨C, hC, hbd⟩
  let N : ℕ := Nat.ceil C + 2
  let i : Fin N := ⟨0, Nat.succ_pos _⟩
  have hspec := hbd N (Nat.le_add_left 2 (Nat.ceil C)) i i
  have hlhs :
      (∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ ∅ (fun _ ↦ true) i i -
        (1 - skMag (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ ∅ (fun _ ↦ true) i ^ 2) *
          ∑ k ∈ Finset.univ.erase i, skScaledMatrix (fun _ ↦ 0) w i k *
            skTwoPt (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ {i} (fun _ ↦ true) k i) ^ 2
        ∂skStdMeasure N) = 1 := by
    simp_rw [skScaledMatrix_zero_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
      sub_zero, skTwoPt_zero_zero_self]
    simp [measureReal_def]
  have hrhs : C / (N : ℝ) ^ (1 + ε / 2) < 1 :=
    div_rpow_lt_one_ceil_add_two hC (by linarith)
  linarith

/-- Without the off-diagonal condition `i ≠ j`, the two-point second moment asymptotic fails for
every `ε > 0`, already at `2 ≤ N`, `t = 0`, `h = 0`, and `i = j`. -/
theorem errata_prop_mij2norm_false_without_ne {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (i j : Fin N),
      |∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ ∅ (fun _ ↦ true) i j) ^ 2
          ∂skStdMeasure N -
        (0 : ℝ) / N * (1 - 0 * skSech4Mean 0 0 (skTapOverlap 0 0))⁻¹ *
          skSech4Mean 0 0 (skTapOverlap 0 0) ^ 2| ≤ C / (N : ℝ) ^ (1 + ε) := by
  rintro ⟨C, hC, hbd⟩
  let N : ℕ := Nat.ceil C + 2
  let i : Fin N := ⟨0, Nat.succ_pos _⟩
  have hspec := hbd N (Nat.le_add_left 2 (Nat.ceil C)) i i
  have hlhs :
      |∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ 0) w) 0 ∅ ∅ (fun _ ↦ true) i i) ^ 2
          ∂skStdMeasure N -
        (0 : ℝ) / N * (1 - 0 * skSech4Mean 0 0 (skTapOverlap 0 0))⁻¹ *
          skSech4Mean 0 0 (skTapOverlap 0 0) ^ 2| = 1 := by
    simp_rw [skScaledMatrix_zero_eq, skTwoPt_zero_zero_self]
    simp [measureReal_def]
  have hrhs : C / (N : ℝ) ^ (1 + ε) < 1 :=
    div_rpow_lt_one_ceil_add_two hC (by linarith)
  linarith

end Errata

end Papers.arxiv_2102_10178
