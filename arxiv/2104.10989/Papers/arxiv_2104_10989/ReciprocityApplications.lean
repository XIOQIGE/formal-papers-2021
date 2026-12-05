module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Uday Kiran, "An Algebraic Approach to
   q-Partial Fractions and Sylvester Denumerants", arXiv:2104.10989,
   https://arxiv.org/abs/2104.10989, DOI: https://doi.org/10.1007/s11139-022-00595-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10989.Reciprocity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rademacher (`k = 2, 3`) and Sylvester (`k = 2`) Reciprocity Applications

Formalizes the low-dimensional reciprocity consequences of `Theorem \ref{k_dim_recip_thm}`
presented in Section 6 (`main.tex`, lines 1175--1208): Rademacher's reciprocity laws for
`k = 2` and `k = 3`, Sylvester's reciprocity law for two-part denumerants and classical
Fourier-Dedekind sums, and explicit counterexamples documenting the three printed errata in
that theorem.

## Main declarations

- **Rademacher Reciprocity (`k = 2`)**: `rademacher_k2_canonical_zero`,
  `rademacher_k2_canonical_pos`, `rademacher_k2_truncated_zero`, `rademacher_k2_truncated_pos`,
  `rademacher_k2_bound_counterexample`.
- **Sylvester Reciprocity (`k = 2`)**: `sylvester_k2_denumerant_reciprocity`,
  `sylvester_k2_denumerant_divisible_counterexample`, `sylvester_k2_canonical`,
  `sylvester_k2_truncated`, `sylvester_k2_divisible_counterexample`.
- **Rademacher Reciprocity (`k = 3`)**: `rademacher_k3_canonical_zero`,
  `rademacher_k3_canonical_pos`, `rademacher_k3_truncated_zero`, `rademacher_k3_truncated_pos`,
  `rademacher_k3_printed_counterexample`.

## Source correspondence (`main.tex`)

- Section 6 Theorem item 1 (Rademacher `k = 2`, lines 1179--1182):
  `rademacher_k2_canonical_zero`, `rademacher_k2_canonical_pos`,
  `rademacher_k2_truncated_zero`, `rademacher_k2_truncated_pos`,
  `rademacher_k2_bound_counterexample`.
- Section 6 Theorem item 2 & Proof (Sylvester `k = 2`, lines 1187--1189, 1205):
  `sylvester_k2_denumerant_reciprocity`, `sylvester_k2_denumerant_divisible_counterexample`,
  `sylvester_k2_canonical`, `sylvester_k2_truncated`, `sylvester_k2_divisible_counterexample`.
- Section 6 Theorem item 3 (Rademacher `k = 3`, lines 1193--1198):
  `rademacher_k3_canonical_zero`, `rademacher_k3_canonical_pos`,
  `rademacher_k3_truncated_zero`, `rademacher_k3_truncated_pos`,
  `rademacher_k3_printed_counterexample`.

## Formalization Notes

- Section 6 Theorem item 1 (Rademacher `k = 2`, lines 1179--1182): uses the truncated decomposition
  dropping the constant term `c_1` (as in Example `{9, 17, 31}`, line 1047) and states the upper
  bound `1 ≤ n < n_1 n_2` instead of `1 ≤ n < n_1 + n_2`; disproved at `n_1 = 3, n_2 = 5, n = 8`
  by `rademacher_k2_bound_counterexample` and proved in both canonical and sharp truncated forms.
- Section 6 Theorem item 2 & Proof (Sylvester `k = 2`, lines 1187--1189 & 1205): requires
  `n_1 ∤ n` and `n_2 ∤ n` (otherwise `d(n; n_1, n_2) + d(n_1 n_2 - n; n_1, n_2) = 2`); disproved
  at `n_1 = 3, n_2 = 5, n = 3` by `sylvester_k2_denumerant_divisible_counterexample` and
  `sylvester_k2_divisible_counterexample`, and proved sharply when `n_1 ∤ n` and `n_2 ∤ n`.
- Section 6 Theorem item 3 (Rademacher `k = 3`, lines 1193--1198): uses the truncated decomposition
  dropping `c_2`, omits the factor `1/2` at `n = 0` (`(2s' - s + 1)/2`), reverses the sign for
  `1 ≤ n < s` (`-(n - 1)(n + 1 - s)/2`), and prints `n < s'` instead of `n < s`; disproved at
  `(2, 3, 5)` by `rademacher_k3_printed_counterexample` and proved in both canonical and repaired
  truncated forms.
-/

public section

namespace Papers.arxiv_2104_10989

open Complex Polynomial
open scoped BigOperators Polynomial PowerSeries

/-! ### Private `eraseFin` evaluation helpers for `k = 2` and `k = 3` -/

private lemma eraseFin_zero_two (a b : ℕ) : eraseFin (0 : Fin 2) ![a, b] = ![b] := by
  ext i; fin_cases i; simp [eraseFin_def]

private lemma eraseFin_one_two (a b : ℕ) : eraseFin (1 : Fin 2) ![a, b] = ![a] := by
  ext i; fin_cases i; simp [eraseFin_def]

private lemma eraseFin_zero_three (a b c : ℕ) : eraseFin (0 : Fin 3) ![a, b, c] = ![b, c] := by
  ext i; fin_cases i <;> simp [eraseFin_def]

private lemma eraseFin_one_three (a b c : ℕ) : eraseFin (1 : Fin 3) ![a, b, c] = ![a, c] := by
  ext i; fin_cases i <;> simp [eraseFin_def]

private lemma eraseFin_two_three (a b c : ℕ) : eraseFin (2 : Fin 3) ![a, b, c] = ![a, b] := by
  ext i; fin_cases i <;> simp [eraseFin_def]

/-! ### Section 6: Rademacher (`k = 2, 3`) and Sylvester (`k = 2`) Reciprocity Consequences -/

/-- Explicit linear formula for `W_1(t; n_1, n_2) = (2t + n_1 + n_2) / (2 n_1 n_2)`. -/
private theorem qpfPolyWave_k2 {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (t : ℚ) :
    qpfPolyWave ![n₁, n₂] (fun _ ↦ 1) 0 1 t =
      (2 * t + (n₁ : ℚ) + (n₂ : ℚ)) / (2 * (n₁ : ℚ) * (n₂ : ℚ)) := by
  have hA : ∀ i : Fin 2, 1 ≤ (![n₁, n₂] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  rw [qpfPolyWave_def]
  have hsum1 : ∑ _l : Fin 2, (1 : ℕ) = 2 := by simp
  simp only [hsum1, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.cast_one, Nat.cast_zero, add_zero, ratChoose_one, ratChoose_zero, mul_one]
  have hc0 : qpfCoeff ![n₁, n₂] (fun _ ↦ 1) 1 0 = ((n₁ : ℚ) * (n₂ : ℚ))⁻¹ := by
    rw [qpfCoeff_one_eq _ hA 0]
    have huniq : ∀ x : {f : Fin 2 → ℕ // ∑ l, f l = 0}, x = ⟨fun _ ↦ 0, by simp⟩ := by
      intro x; apply Subtype.ext; ext i
      exact Finset.sum_eq_zero_iff.mp x.2 i (Finset.mem_univ i)
    rw [Finset.sum_eq_single ⟨fun _ ↦ 0, by simp⟩ (fun x _ hx ↦ absurd (huniq x) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Fin.prod_univ_two]
  have hc1 : qpfCoeff ![n₁, n₂] (fun _ ↦ 1) 1 1 =
      ((n₁ : ℚ) * (n₂ : ℚ))⁻¹ * (((n₁ : ℚ) - 1) / 2 + ((n₂ : ℚ) - 1) / 2) := by
    rw [qpfCoeff_one_eq _ hA 1]
    have hprod : ∏ l : Fin 2, ((![n₁, n₂] : Fin 2 → ℕ) l : ℚ) = (n₁ : ℚ) * (n₂ : ℚ) := by
      simp [Fin.prod_univ_two]
    rw [hprod]; congr 1
    let e0 : {f : Fin 2 → ℕ // ∑ l, f l = 1} := ⟨![1, 0], by decide⟩
    let e1 : {f : Fin 2 → ℕ // ∑ l, f l = 1} := ⟨![0, 1], by decide⟩
    have huniv : (Finset.univ : Finset {f : Fin 2 → ℕ // ∑ l, f l = 1}) = {e0, e1} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [Fin.sum_univ_two] at hf
      have hcases : (f 0 = 1 ∧ f 1 = 0) ∨ (f 0 = 0 ∧ f 1 = 1) := by omega
      rcases hcases with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [e0, h0, h1']
      · right; apply Subtype.ext; ext i; fin_cases i <;> simp [e1, h0, h1']
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [e0, e1, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      fPoly_zero_eval_one, fPoly_one_eval_one h1, fPoly_one_eval_one h2]
    ring
  rw [hc0, hc1]
  have hn1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn1, hn2]; ring

/-- **Rademacher Reciprocity (`k = 2`), canonical `q`-partial fraction form (`t = 0`)**:
for coprime `n_1, n_2 ≥ 2`,
`n_1 n_2 (s_0(n_2; n_1) + s_0(n_1; n_2)) = n_1 n_2 - (n_1 + n_2) / 2`. -/
theorem rademacher_k2_canonical_zero {n₁ n₂ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) :
    (n₁ : ℂ) * (n₂ : ℂ) * (classicalFDS 0 ![n₂] n₁ + classicalFDS 0 ![n₁] n₂) =
      (n₁ : ℂ) * (n₂ : ℂ) - ((n₁ : ℂ) + (n₂ : ℂ)) / 2 := by
  have hn : ∀ j : Fin 2, 2 ≤ (![n₁, n₂] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> assumption
  have hcop' : Pairwise fun i j : Fin 2 ↦
      Nat.Coprime ((![n₁, n₂] : Fin 2 → ℕ) i) ((![n₁, n₂] : Fin 2 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  have hdeg : (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, Fin.sum_univ_two]; exact WithBot.coe_lt_coe.mpr (by simp; omega)
  have h := k_dim_reciprocity_zero ![n₁, n₂] 0 1 hn hcop' hdeg
  rw [Fin.sum_univ_two, qpfPolyWave_k2 (by omega) (by omega) 0] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eraseFin_zero_two, eraseFin_one_two,
    ← classicalFDS_eq_genFDS, Polynomial.eval_one] at h
  rw [h]
  have hn1 : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hn1, hn2]; ring

/-- **Rademacher Reciprocity (`k = 2`), canonical `q`-partial fraction form (`1 ≤ t < n_1 + n_2`)**:
for coprime `n_1, n_2 ≥ 2`,
`n_1 n_2 (s_t(n_2; n_1) + s_t(n_1; n_2)) = t - (n_1 + n_2) / 2`. -/
theorem rademacher_k2_canonical_pos {n₁ n₂ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) (ht1 : 1 ≤ t) (htlt : t < n₁ + n₂) :
    (n₁ : ℂ) * (n₂ : ℂ) * (classicalFDS (t : ℤ) ![n₂] n₁ + classicalFDS (t : ℤ) ![n₁] n₂) =
      (t : ℂ) - ((n₁ : ℂ) + (n₂ : ℂ)) / 2 := by
  have hn : ∀ j : Fin 2, 2 ≤ (![n₁, n₂] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> assumption
  have hcop' : Pairwise fun i j : Fin 2 ↦
      Nat.Coprime ((![n₁, n₂] : Fin 2 → ℕ) i) ((![n₁, n₂] : Fin 2 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  have htdeg : (t : WithBot ℕ) + (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, add_zero, Fin.sum_univ_two]
    exact WithBot.coe_lt_coe.mpr (by simp; omega)
  have h := k_dim_reciprocity_pos ![n₁, n₂] 0 1 hn hcop' ht1 htdeg
  rw [Fin.sum_univ_two, qpfPolyWave_k2 (by omega) (by omega) (-(t : ℚ))] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eraseFin_zero_two, eraseFin_one_two,
    ← classicalFDS_eq_genFDS] at h
  rw [h]
  have hn1 : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hn1, hn2]; ring

/-- **Rademacher Reciprocity (`k = 2`), repaired truncated form (`main.tex`, lines 1179--1182)**:
absorbing the constant term `c_1 = (n_1 + n_2 - 2) / (2 n_1 n_2)` into the periodic numerators
gives `n_1 n_2 - 1` at `t = 0` and `t - 1` for `1 ≤ t < n_1 + n_2`. -/
theorem rademacher_k2_truncated_zero {n₁ n₂ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) :
    (n₁ : ℂ) * (n₂ : ℂ) * (classicalFDS 0 ![n₂] n₁ + classicalFDS 0 ![n₁] n₂) +
        ((n₁ : ℂ) + (n₂ : ℂ) - 2) / 2 =
      (n₁ : ℂ) * (n₂ : ℂ) - 1 := by
  rw [rademacher_k2_canonical_zero h1 h2 hcop]; ring

/-- **Rademacher Reciprocity (`k = 2`), repaired truncated form (`1 ≤ t < n_1 + n_2`)**. -/
theorem rademacher_k2_truncated_pos {n₁ n₂ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) (ht1 : 1 ≤ t) (htlt : t < n₁ + n₂) :
    (n₁ : ℂ) * (n₂ : ℂ) * (classicalFDS (t : ℤ) ![n₂] n₁ + classicalFDS (t : ℤ) ![n₁] n₂) +
        ((n₁ : ℂ) + (n₂ : ℂ) - 2) / 2 =
      (t : ℂ) - 1 := by
  rw [rademacher_k2_canonical_pos h1 h2 hcop ht1 htlt]; ring

/-- **Source erratum counterexample (`main.tex`, lines 1179--1180)**: the printed bound
`1 ≤ n < n_1 n_2` fails at `n = n_1 + n_2 < n_1 n_2`; for `(n_1, n_2) = (3, 5)` and `n = 8 < 15`,
the truncated LHS evaluates to `-8` whereas `n - 1 = 7`. -/
theorem rademacher_k2_bound_counterexample :
    (3 : ℂ) * (5 : ℂ) * (classicalFDS 8 ![5] 3 + classicalFDS 8 ![3] 5) +
        ((3 : ℂ) + (5 : ℂ) - 2) / 2 ≠ (8 : ℂ) - 1 := by
  have h73 : classicalFDS 8 ![5] 3 = classicalFDS (-7) ![5] 3 := by
    have h := genFDS_sub_mul_period (b := 3) 0 1 1 8 5 3 ![5] (by omega) (dvd_refl 3)
    simpa [classicalFDS_eq_genFDS] using h.symm
  have h75 : classicalFDS 8 ![3] 5 = classicalFDS (-7) ![3] 5 := by
    have h := genFDS_sub_mul_period (b := 5) 0 1 1 8 3 5 ![3] (by omega) (dvd_refl 5)
    simpa [classicalFDS_eq_genFDS] using h.symm
  have hd7 : (denumerant 7 ![3, 5] : ℂ) =
      (qpfPolyWave ![3, 5] (fun _ ↦ 1) 0 1 7 : ℂ) +
        (classicalFDS (-7) ![5] 3 + classicalFDS (-7) ![3] 5) := by
    have hn : ∀ j : Fin 2, 2 ≤ (![3, 5] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> decide
    have hr : ∀ j : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ 1) j := fun _ ↦ le_rfl
    have hcop : Pairwise fun i j : Fin 2 ↦
        Nat.Coprime ((![3, 5] : Fin 2 → ℕ) i) ((![3, 5] : Fin 2 → ℕ) j) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    have hdeg : (1 : ℚ[X]).degree <
        ((0 + ∑ j : Fin 2, 1 * (![3, 5] : Fin 2 → ℕ) j : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_one, Fin.sum_univ_two]; exact WithBot.coe_lt_coe.mpr (by decide)
    have hden := ratGenCoeff_eq_denumerant ![3, 5] (fun _ ↦ 1) 0 1 ![3, 5]
      (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide)
      (by simp) 7
    have hwd := ratGenCoeff_eq_wave_decomp ![3, 5] (fun _ ↦ 1) 0 1 hn hr hcop hdeg 7
    rw [hden] at hwd
    have hwdC : (denumerant 7 ![3, 5] : ℂ) =
        (qpfPolyWave ![3, 5] (fun _ ↦ 1) 0 1 7 : ℂ) +
          ∑ j : Fin 2, (sylvesterWave ![3, 5] (fun _ ↦ 1) 0 1 j 7 : ℂ) := by
      exact_mod_cast hwd
    rw [hwdC, Fin.sum_univ_two,
      sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 0 hn hr rfl hcop 7,
      sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 1 hn hr rfl hcop 7,
      waveLeadingCoeff_eq_genFDS, waveLeadingCoeff_eq_genFDS]
    simp [eraseFin_zero_two, eraseFin_one_two, classicalFDS_eq_genFDS]
  have hd7_val : denumerant 7 ![3, 5] = 0 := by
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> decide)]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ↦ ?_)
    rw [Fin.sum_univ_two]; simp; omega
  rw [hd7_val, qpfPolyWave_k2 (by omega) (by omega) 7] at hd7
  rw [h73, h75]
  have hsum : classicalFDS (-7) ![5] 3 + classicalFDS (-7) ![3] 5 = -(11 : ℂ) / 15 := by
    push_cast at hd7; linear_combination hd7.symm
  rw [hsum]; norm_num

/-- **Sylvester Reciprocity for two-part denumerants (sharp form of `main.tex`, line 1205)**:
for coprime `n_1, n_2 ≥ 2` and `1 ≤ t < n_1 n_2` with `n_1 ∤ t` and `n_2 ∤ t`,
`d(t; n_1, n_2) + d(n_1 n_2 - t; n_1, n_2) = 1`. -/
theorem sylvester_k2_denumerant_reciprocity {n₁ n₂ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) (ht1 : 1 ≤ t) (htlt : t < n₁ * n₂)
    (hnd1 : ¬(n₁ ∣ t)) (hnd2 : ¬(n₂ ∣ t)) :
    denumerant t ![n₁, n₂] + denumerant (n₁ * n₂ - t) ![n₁, n₂] = 1 := by
  have hcard_le : ∀ u : ℕ, u < n₁ * n₂ → denumerant u ![n₁, n₂] ≤ 1 := fun u hu ↦ by
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> (dsimp; omega))]
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    have ha_eq : a 0 * n₁ + a 1 * n₂ = u := by simpa [Fin.sum_univ_two] using ha.2
    have hb_eq : b 0 * n₁ + b 1 * n₂ = u := by simpa [Fin.sum_univ_two] using hb.2
    have ha0 : a 0 < n₂ := by nlinarith
    have hb0 : b 0 < n₂ := by nlinarith
    have haZ : (a 0 : ℤ) * (n₁ : ℤ) + (a 1 : ℤ) * (n₂ : ℤ) = (u : ℤ) := by exact_mod_cast ha_eq
    have hbZ : (b 0 : ℤ) * (n₁ : ℤ) + (b 1 : ℤ) * (n₂ : ℤ) = (u : ℤ) := by exact_mod_cast hb_eq
    have hdvd : (n₂ : ℤ) ∣ ((a 0 : ℤ) - (b 0 : ℤ)) * (n₁ : ℤ) :=
      ⟨(b 1 : ℤ) - (a 1 : ℤ), by linarith⟩
    have hcopZ : IsCoprime (n₂ : ℤ) (n₁ : ℤ) := hcop.symm.isCoprime
    have hdvd0 : (n₂ : ℤ) ∣ (a 0 : ℤ) - (b 0 : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
    have ha0b0 : a 0 = b 0 := by
      obtain ⟨q, hq⟩ := hdvd0
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq; omega
    have ha1b1 : a 1 = b 1 := by nlinarith
    ext i; fin_cases i <;> assumption
  have hrep : (∃ x y : ℕ, x * n₁ + y * n₂ = t) ∨
      (∃ x y : ℕ, x * n₁ + y * n₂ = n₁ * n₂ - t) := by
    obtain ⟨u, v, huv⟩ := hcop.isCoprime
    set x0 : ℕ := ((u * (t : ℤ)) % (n₂ : ℤ)).toNat
    have hx0_cast : (x0 : ℤ) = (u * (t : ℤ)) % (n₂ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hx0_lt : x0 < n₂ := Int.ofNat_lt.mp (hx0_cast ▸ Int.emod_lt_of_pos _ (by omega))
    have hx0_pos : 1 ≤ x0 := by
      by_contra h0
      have hx00 : x0 = 0 := by omega
      have hdvd : (n₂ : ℤ) ∣ u * (t : ℤ) := Int.dvd_of_emod_eq_zero (by rw [← hx0_cast, hx00]; rfl)
      have hdvd_t : (n₂ : ℤ) ∣ (t : ℤ) := by
        have h1' : (t : ℤ) = (u * (t : ℤ)) * (n₁ : ℤ) + (v * (t : ℤ)) * (n₂ : ℤ) := by
          linear_combination -(t : ℤ) * huv
        rw [h1']
        exact dvd_add (dvd_mul_of_dvd_left hdvd _) (dvd_mul_left _ _)
      exact hnd2 (Int.natCast_dvd_natCast.mp hdvd_t)
    have hdvd_diff : (n₂ : ℤ) ∣ (t : ℤ) - (x0 : ℤ) * (n₁ : ℤ) := by
      have h1' : (t : ℤ) - (u * (t : ℤ)) * (n₁ : ℤ) = (v * (t : ℤ)) * (n₂ : ℤ) := by
        linear_combination -(t : ℤ) * huv
      have h2' : (n₂ : ℤ) ∣ (u * (t : ℤ)) - (x0 : ℤ) := by
        rw [hx0_cast]
        exact ⟨(u * (t : ℤ)) / (n₂ : ℤ),
          by linarith [Int.emod_add_mul_ediv (u * (t : ℤ)) (n₂ : ℤ)]⟩
      have h3' : (t : ℤ) - (x0 : ℤ) * (n₁ : ℤ) =
          ((t : ℤ) - (u * (t : ℤ)) * (n₁ : ℤ)) + ((u * (t : ℤ)) - (x0 : ℤ)) * (n₁ : ℤ) := by ring
      rw [h3', h1']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left h2' _)
    obtain ⟨y, hy⟩ := hdvd_diff
    by_cases hy0 : 0 ≤ y
    · left
      refine ⟨x0, y.toNat, ?_⟩
      have hyc : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
      nlinarith
    · right
      refine ⟨n₂ - x0, (-y).toNat, ?_⟩
      have hyc : ((-y).toNat : ℤ) = -y := Int.toNat_of_nonneg (by omega)
      have hx0le : x0 ≤ n₂ := by omega
      have hcast1 : ((n₂ - x0 : ℕ) : ℤ) = (n₂ : ℤ) - (x0 : ℤ) := Int.ofNat_sub hx0le
      have hcast2 : ((n₁ * n₂ - t : ℕ) : ℤ) = (n₁ : ℤ) * (n₂ : ℤ) - (t : ℤ) :=
        Int.ofNat_sub (by omega)
      nlinarith
  have hnot_both : ¬((∃ x y : ℕ, x * n₁ + y * n₂ = t) ∧
      (∃ x y : ℕ, x * n₁ + y * n₂ = n₁ * n₂ - t)) := by
    rintro ⟨⟨x1, y1, h1'⟩, ⟨x2, y2, h2'⟩⟩
    have hsum : (x1 + x2) * n₁ + (y1 + y2) * n₂ = n₁ * n₂ := by rw [add_mul, add_mul]; omega
    have hx1_pos : 1 ≤ x1 := by
      by_contra h0; have : x1 = 0 := by omega
      exact hnd2 ⟨y1, by rw [this, zero_mul, zero_add] at h1'; linarith⟩
    have hy1_pos : 1 ≤ y1 := by
      by_contra h0; have : y1 = 0 := by omega
      exact hnd1 ⟨x1, by rw [this, zero_mul, add_zero] at h1'; linarith⟩
    have hx2_pos : 1 ≤ x2 := by
      by_contra h0; have : x2 = 0 := by omega
      have hdvd : n₂ ∣ n₁ * n₂ - t := ⟨y2, by rw [this, zero_mul, zero_add] at h2'; linarith⟩
      exact hnd2 ((Nat.dvd_sub_iff_right (by omega) (dvd_mul_left n₂ n₁)).mp hdvd)
    have hy2_pos : 1 ≤ y2 := by
      by_contra h0; have : y2 = 0 := by omega
      have hdvd : n₁ ∣ n₁ * n₂ - t := ⟨x2, by rw [this, zero_mul, add_zero] at h2'; linarith⟩
      exact hnd1 ((Nat.dvd_sub_iff_right (by omega) (dvd_mul_right n₁ n₂)).mp hdvd)
    have hdvd_x : n₂ ∣ x1 + x2 := by
      have : n₂ ∣ (x1 + x2) * n₁ := ⟨n₁ - (y1 + y2), by
        have : y1 + y2 ≤ n₁ := by nlinarith
        rw [Nat.mul_sub_left_distrib, mul_comm n₂ n₁, mul_comm n₂ (y1 + y2)]; omega⟩
      exact hcop.symm.dvd_of_dvd_mul_right this
    have hx_ge : n₂ ≤ x1 + x2 := Nat.le_of_dvd (by omega) hdvd_x
    nlinarith
  have hpos_iff : ∀ u : ℕ, (∃ x y : ℕ, x * n₁ + y * n₂ = u) → 1 ≤ denumerant u ![n₁, n₂] := by
    rintro u ⟨x, y, hxy⟩
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> (dsimp; omega))]
    refine Finset.card_pos.mpr ⟨![x, y], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      by simpa [Fin.sum_univ_two] using hxy⟩⟩
    fin_cases i
    · exact Finset.mem_range.mpr (by dsimp; nlinarith)
    · exact Finset.mem_range.mpr (by dsimp; nlinarith)
  have hzero_of_not : ∀ u : ℕ, ¬(∃ x y : ℕ, x * n₁ + y * n₂ = u) → denumerant u ![n₁, n₂] = 0 := by
    intro u hnot
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> (dsimp; omega))]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f _ hf ↦ ?_)
    exact hnot ⟨f 0, f 1, by simpa [Fin.sum_univ_two] using hf⟩
  have hle1 := hcard_le t htlt
  have hle2 := hcard_le (n₁ * n₂ - t) (by omega)
  rcases hrep with hex1 | hex2
  · have hpos1 := hpos_iff t hex1
    have hzero2 := hzero_of_not (n₁ * n₂ - t) fun hex2 ↦ hnot_both ⟨hex1, hex2⟩
    omega
  · have hpos2 := hpos_iff (n₁ * n₂ - t) hex2
    have hzero1 := hzero_of_not t fun hex1 ↦ hnot_both ⟨hex1, hex2⟩
    omega

/-- **Source erratum counterexample (`main.tex`, line 1205)**:
`d(t; n_1, n_2) + d(n_1 n_2 - t; n_1, n_2) = 1` fails when `n_1 ∣ t` or `n_2 ∣ t`; for
`(n_1, n_2) = (3, 5)` and `t = 3`, `d(3) + d(12) = 2 ≠ 1`. -/
theorem sylvester_k2_denumerant_divisible_counterexample :
    denumerant 3 ![3, 5] + denumerant (3 * 5 - 3) ![3, 5] = 2 := by
  have hd3 : denumerant 3 ![3, 5] = 1 := by
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> decide)]
    have hset : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 4).filter
        (fun x ↦ ∑ j : Fin 2, x j * (![3, 5] : Fin 2 → ℕ) j = 3) = {![1, 0]} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩; ext i; fin_cases i <;> (simp; omega)
      · rintro rfl; refine ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
    rw [hset, Finset.card_singleton]
  have hd12 : denumerant 12 ![3, 5] = 1 := by
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> decide)]
    have hset : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 13).filter
        (fun x ↦ ∑ j : Fin 2, x j * (![3, 5] : Fin 2 → ℕ) j = 12) = {![4, 0]} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩; ext i; fin_cases i <;> (simp; omega)
      · rintro rfl; refine ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
    rw [hset, Finset.card_singleton]
  norm_num [hd3, hd12]

/-- **Sylvester Reciprocity (`k = 2`), canonical form**: for coprime `n_1, n_2 ≥ 2` and
`1 ≤ t < n_1 n_2` with `n_1 ∤ t` and `n_2 ∤ t`,
`n_1 n_2 (s_t(n_2; n_1) + s_{-t}(n_2; n_1) + s_t(n_1; n_2) + s_{-t}(n_1; n_2)) = -(n_1 + n_2)`. -/
theorem sylvester_k2_canonical {n₁ n₂ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) (ht1 : 1 ≤ t) (htlt : t < n₁ * n₂)
    (hnd1 : ¬(n₁ ∣ t)) (hnd2 : ¬(n₂ ∣ t)) :
    (n₁ : ℂ) * (n₂ : ℂ) *
      (classicalFDS (t : ℤ) ![n₂] n₁ + classicalFDS (-(t : ℤ)) ![n₂] n₁ +
        classicalFDS (t : ℤ) ![n₁] n₂ + classicalFDS (-(t : ℤ)) ![n₁] n₂) =
      -((n₁ : ℂ) + (n₂ : ℂ)) := by
  have hn : ∀ j : Fin 2, 2 ≤ (![n₁, n₂] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> assumption
  have hr : ∀ j : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ 1) j := fun _ ↦ le_rfl
  have hcop' : Pairwise fun i j : Fin 2 ↦
      Nat.Coprime ((![n₁, n₂] : Fin 2 → ℕ) i) ((![n₁, n₂] : Fin 2 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  have hdeg : (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 2, 1 * (![n₁, n₂] : Fin 2 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, Fin.sum_univ_two]; exact WithBot.coe_lt_coe.mpr (by simp; omega)
  have hdecomp : ∀ u : ℕ, (denumerant u ![n₁, n₂] : ℂ) =
      ((2 * (u : ℂ) + (n₁ : ℂ) + (n₂ : ℂ)) / (2 * (n₁ : ℂ) * (n₂ : ℂ))) +
        (classicalFDS (-(u : ℤ)) ![n₂] n₁ + classicalFDS (-(u : ℤ)) ![n₁] n₂) := fun u ↦ by
    have hden := ratGenCoeff_eq_denumerant ![n₁, n₂] (fun _ ↦ 1) 0 1 ![n₁, n₂]
      (fun j ↦ by fin_cases j <;> (simp; omega))
      (fun j ↦ by fin_cases j <;> (simp; omega)) (by simp) u
    have hwd := ratGenCoeff_eq_wave_decomp ![n₁, n₂] (fun _ ↦ 1) 0 1 hn hr hcop' hdeg u
    rw [hden] at hwd
    have hwdC : (denumerant u ![n₁, n₂] : ℂ) =
        (qpfPolyWave ![n₁, n₂] (fun _ ↦ 1) 0 1 u : ℂ) +
          ∑ j : Fin 2, (sylvesterWave ![n₁, n₂] (fun _ ↦ 1) 0 1 j u : ℂ) := by
      exact_mod_cast hwd
    rw [hwdC, qpfPolyWave_k2 (by omega) (by omega) u, Fin.sum_univ_two,
      sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 0 hn hr rfl hcop' u,
      sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 1 hn hr rfl hcop' u,
      waveLeadingCoeff_eq_genFDS, waveLeadingCoeff_eq_genFDS]
    simp [eraseFin_zero_two, eraseFin_one_two, classicalFDS_eq_genFDS]
  have hsyl := congrArg (Nat.cast (R := ℂ))
    (sylvester_k2_denumerant_reciprocity h1 h2 hcop ht1 htlt hnd1 hnd2)
  rw [Nat.cast_add, Nat.cast_one, hdecomp t, hdecomp (n₁ * n₂ - t)] at hsyl
  have hper1 : classicalFDS (-((n₁ * n₂ - t : ℕ) : ℤ)) ![n₂] n₁ =
      classicalFDS (t : ℤ) ![n₂] n₁ := by
    have h := genFDS_sub_mul_period (b := n₁) 0 1 1 (t : ℤ) (n₂ : ℤ) (n₁ : ℤ) ![n₂]
      (by omega) (dvd_refl _)
    have heq : (t : ℤ) - (n₂ : ℤ) * (n₁ : ℤ) = -((n₁ * n₂ - t : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (by omega), Nat.cast_mul]; ring
    rw [← heq]; simpa [classicalFDS_eq_genFDS] using h
  have hper2 : classicalFDS (-((n₁ * n₂ - t : ℕ) : ℤ)) ![n₁] n₂ =
      classicalFDS (t : ℤ) ![n₁] n₂ := by
    have h := genFDS_sub_mul_period (b := n₂) 0 1 1 (t : ℤ) (n₁ : ℤ) (n₂ : ℤ) ![n₁]
      (by omega) (dvd_refl _)
    have heq : (t : ℤ) - (n₁ : ℤ) * (n₂ : ℤ) = -((n₁ * n₂ - t : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (by omega), Nat.cast_mul]; ring
    rw [← heq]; simpa [classicalFDS_eq_genFDS] using h
  rw [hper1, hper2, Nat.cast_sub (by omega), Nat.cast_mul] at hsyl
  have hn1 : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpoly_sum :
      (2 * (t : ℂ) + (n₁ : ℂ) + (n₂ : ℂ)) / (2 * (n₁ : ℂ) * (n₂ : ℂ)) +
      (2 * ((n₁ : ℂ) * (n₂ : ℂ) - (t : ℂ)) + (n₁ : ℂ) + (n₂ : ℂ)) / (2 * (n₁ : ℂ) * (n₂ : ℂ)) =
      1 + ((n₁ : ℂ) + (n₂ : ℂ)) / ((n₁ : ℂ) * (n₂ : ℂ)) := by
    field_simp [hn1, hn2]; ring
  have hsum_fds :
      classicalFDS (t : ℤ) ![n₂] n₁ + classicalFDS (-(t : ℤ)) ![n₂] n₁ +
        classicalFDS (t : ℤ) ![n₁] n₂ + classicalFDS (-(t : ℤ)) ![n₁] n₂ =
      -((n₁ : ℂ) + (n₂ : ℂ)) / ((n₁ : ℂ) * (n₂ : ℂ)) := by
    linear_combination hsyl - hpoly_sum
  rw [hsum_fds]; field_simp [hn1, hn2]

/-- **Sylvester Reciprocity (`k = 2`), repaired truncated form (`main.tex`, lines 1187--1189)**:
absorbing `c_1 = (n_1 + n_2 - 2) / (2 n_1 n_2)` into the periodic numerators gives
`-1/2 * (n_2 (c_t + c_{-t}) + n_1 (c_t + c_{-t})) = 1` whenever `n_1 ∤ t` and `n_2 ∤ t`. -/
theorem sylvester_k2_truncated {n₁ n₂ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) (ht1 : 1 ≤ t) (htlt : t < n₁ * n₂)
    (hnd1 : ¬(n₁ ∣ t)) (hnd2 : ¬(n₂ ∣ t)) :
    -((n₁ : ℂ) * (n₂ : ℂ) *
        (classicalFDS (t : ℤ) ![n₂] n₁ + classicalFDS (-(t : ℤ)) ![n₂] n₁ +
          classicalFDS (t : ℤ) ![n₁] n₂ + classicalFDS (-(t : ℤ)) ![n₁] n₂) +
      ((n₁ : ℂ) + (n₂ : ℂ) - 2)) / 2 = 1 := by
  rw [sylvester_k2_canonical h1 h2 hcop ht1 htlt hnd1 hnd2]; ring

/-- **Source erratum counterexample (`main.tex`, lines 1187--1189)**: for `(n_1, n_2) = (3, 5)` and
`t = 3`, `3 ∣ t` and the truncated Sylvester expression equals `-13/2 ≠ 1`. -/
theorem sylvester_k2_divisible_counterexample :
    -((3 : ℂ) * (5 : ℂ) *
        (classicalFDS 3 ![5] 3 + classicalFDS (-3) ![5] 3 +
          classicalFDS 3 ![3] 5 + classicalFDS (-3) ![3] 5) +
      ((3 : ℂ) + (5 : ℂ) - 2)) / 2 ≠ 1 := by
  have h1 : (3 : ℂ) * (5 : ℂ) * (classicalFDS 3 ![5] 3 + classicalFDS 3 ![3] 5) = (3 : ℂ) - 4 := by
    simpa [show ((3 : ℂ) + 5) / 2 = 4 by norm_num] using
      rademacher_k2_canonical_pos (n₁ := 3) (n₂ := 5) (t := 3) (by omega) (by omega)
        (by decide) (by omega) (by omega)
  have hn : ∀ j : Fin 2, 2 ≤ (![3, 5] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hr : ∀ j : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ 1) j := fun _ ↦ le_rfl
  have hcop : Pairwise fun i j : Fin 2 ↦
      Nat.Coprime ((![3, 5] : Fin 2 → ℕ) i) ((![3, 5] : Fin 2 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hdeg : (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 2, 1 * (![3, 5] : Fin 2 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, Fin.sum_univ_two]; exact WithBot.coe_lt_coe.mpr (by decide)
  have hd3 : (denumerant 3 ![3, 5] : ℂ) =
      (qpfPolyWave ![3, 5] (fun _ ↦ 1) 0 1 3 : ℂ) +
        (classicalFDS (-3) ![5] 3 + classicalFDS (-3) ![3] 5) := by
    have hden := ratGenCoeff_eq_denumerant ![3, 5] (fun _ ↦ 1) 0 1 ![3, 5]
      (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide) (by simp) 3
    have hwd := ratGenCoeff_eq_wave_decomp ![3, 5] (fun _ ↦ 1) 0 1 hn hr hcop hdeg 3
    rw [hden] at hwd
    have hwdC : (denumerant 3 ![3, 5] : ℂ) =
        (qpfPolyWave ![3, 5] (fun _ ↦ 1) 0 1 3 : ℂ) +
          ∑ j : Fin 2, (sylvesterWave ![3, 5] (fun _ ↦ 1) 0 1 j 3 : ℂ) := by
      exact_mod_cast hwd
    rw [hwdC, Fin.sum_univ_two,
      sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 0 hn hr rfl hcop 3,
      sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 1 hn hr rfl hcop 3,
      waveLeadingCoeff_eq_genFDS, waveLeadingCoeff_eq_genFDS]
    simp [eraseFin_zero_two, eraseFin_one_two, classicalFDS_eq_genFDS]
  have hd3_val : denumerant 3 ![3, 5] = 1 := by
    rw [denumerant_eq_finset_card _ _ (fun i ↦ by fin_cases i <;> decide)]
    have hset : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 4).filter
        (fun x ↦ ∑ j : Fin 2, x j * (![3, 5] : Fin 2 → ℕ) j = 3) = {![1, 0]} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩; ext i; fin_cases i <;> (simp; omega)
      · rintro rfl; refine ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
    rw [hset, Finset.card_singleton]
  rw [hd3_val, qpfPolyWave_k2 (by omega) (by omega) 3] at hd3
  have hm3 : (3 : ℂ) * (5 : ℂ) * (classicalFDS (-3) ![5] 3 + classicalFDS (-3) ![3] 5) = 8 := by
    push_cast at hd3; linear_combination -15 * hd3
  have htot : (3 : ℂ) * (5 : ℂ) *
      (classicalFDS 3 ![5] 3 + classicalFDS (-3) ![5] 3 +
        classicalFDS 3 ![3] 5 + classicalFDS (-3) ![3] 5) = 7 := by
    linear_combination h1 + hm3
  rw [htot]; norm_num

/-- Explicit quadratic decomposition of `W_1(t; n_1, n_2, n_3)` separating the truncated part
`(t + 1)(t + s - 1) / (2 s')` and the constant term `c_2`. -/
private theorem qpfPolyWave_k3_split {n₁ n₂ n₃ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (h3 : 1 ≤ n₃)
    (t : ℚ) :
    qpfPolyWave ![n₁, n₂, n₃] (fun _ ↦ 1) 0 1 t =
      (t + 1) * (t + (n₁ : ℚ) + (n₂ : ℚ) + (n₃ : ℚ) - 1) /
          (2 * (n₁ : ℚ) * (n₂ : ℚ) * (n₃ : ℚ)) +
        qpfCoeff ![n₁, n₂, n₃] (fun _ ↦ 1) 1 2 := by
  have hA : ∀ i : Fin 3, 1 ≤ (![n₁, n₂, n₃] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  rw [qpfPolyWave_def]
  have hsum1 : ∑ _l : Fin 3, (1 : ℕ) = 3 := by simp
  simp only [hsum1, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, ratChoose_zero,
    ratChoose_one, mul_one]
  have hc0 : qpfCoeff ![n₁, n₂, n₃] (fun _ ↦ 1) 1 0 = ((n₁ : ℚ) * (n₂ : ℚ) * (n₃ : ℚ))⁻¹ := by
    rw [qpfCoeff_one_eq _ hA 0]
    have huniq : ∀ x : {f : Fin 3 → ℕ // ∑ l, f l = 0}, x = ⟨fun _ ↦ 0, by simp⟩ := by
      intro x; apply Subtype.ext; ext i
      exact Finset.sum_eq_zero_iff.mp x.2 i (Finset.mem_univ i)
    rw [Finset.sum_eq_single ⟨fun _ ↦ 0, by simp⟩ (fun x _ hx ↦ absurd (huniq x) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Fin.prod_univ_three, mul_assoc]
  have hc1 : qpfCoeff ![n₁, n₂, n₃] (fun _ ↦ 1) 1 1 =
      ((n₁ : ℚ) * (n₂ : ℚ) * (n₃ : ℚ))⁻¹ *
        (((n₁ : ℚ) - 1) / 2 + ((n₂ : ℚ) - 1) / 2 + ((n₃ : ℚ) - 1) / 2) := by
    rw [qpfCoeff_one_eq _ hA 1]
    have hprod : ∏ l : Fin 3, ((![n₁, n₂, n₃] : Fin 3 → ℕ) l : ℚ) =
        (n₁ : ℚ) * (n₂ : ℚ) * (n₃ : ℚ) := by simp [Fin.prod_univ_three, mul_assoc]
    rw [hprod]; congr 1
    let e0 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![1, 0, 0], by decide⟩
    let e1 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![0, 1, 0], by decide⟩
    let e2 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![0, 0, 1], by decide⟩
    have huniv : (Finset.univ : Finset {f : Fin 3 → ℕ // ∑ l, f l = 1}) = {e0, e1, e2} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [Fin.sum_univ_three] at hf
      have hcases : (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 0) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 0) ∨
          (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1) := by omega
      rcases hcases with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [e0, h0, h1', h2']
      · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [e1, h0, h1', h2']
      · right; right; apply Subtype.ext; ext i; fin_cases i <;> simp [e2, h0, h1', h2']
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [e0, e1, e2, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, fPoly_zero_eval_one,
      fPoly_one_eval_one h1, fPoly_one_eval_one h2, fPoly_one_eval_one h3]
    ring
  rw [hc0, hc1, ratChoose_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul]
  have hn1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn3 : (n₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  norm_num; field_simp [hn1, hn2, hn3]; ring

/-- **Rademacher Reciprocity (`k = 3`), canonical `q`-partial fraction form (`t = 0`)**. -/
theorem rademacher_k3_canonical_zero {n₁ n₂ n₃ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) (h3 : 2 ≤ n₃)
    (h12 : Nat.Coprime n₁ n₂) (h13 : Nat.Coprime n₁ n₃) (h23 : Nat.Coprime n₂ n₃) :
    (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ) *
      (classicalFDS 0 ![n₂, n₃] n₁ + classicalFDS 0 ![n₁, n₃] n₂ + classicalFDS 0 ![n₁, n₂] n₃) =
      (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ) *
        (1 - (qpfPolyWave ![n₁, n₂, n₃] (fun _ ↦ 1) 0 1 0 : ℂ)) := by
  have hn : ∀ j : Fin 3, 2 ≤ (![n₁, n₂, n₃] : Fin 3 → ℕ) j := fun j ↦ by fin_cases j <;> assumption
  have hcop : Pairwise fun i j : Fin 3 ↦
      Nat.Coprime ((![n₁, n₂, n₃] : Fin 3 → ℕ) i) ((![n₁, n₂, n₃] : Fin 3 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact h12.symm
    · exact absurd rfl hij
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hij
  have hdeg : (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 3, (![n₁, n₂, n₃] : Fin 3 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, Fin.sum_univ_three]; exact WithBot.coe_lt_coe.mpr (by simp; omega)
  have h := k_dim_reciprocity_zero ![n₁, n₂, n₃] 0 1 hn hcop hdeg
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eraseFin_zero_three, eraseFin_one_three,
    eraseFin_two_three, ← classicalFDS_eq_genFDS, Polynomial.eval_one] at h
  rw [h]; push_cast; ring

/-- **Rademacher Reciprocity (`k = 3`), canonical `q`-partial fraction form
(`1 ≤ t < n_1 + n_2 + n_3`)**. -/
theorem rademacher_k3_canonical_pos {n₁ n₂ n₃ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) (h3 : 2 ≤ n₃)
    (h12 : Nat.Coprime n₁ n₂) (h13 : Nat.Coprime n₁ n₃) (h23 : Nat.Coprime n₂ n₃)
    (ht1 : 1 ≤ t) (htlt : t < n₁ + n₂ + n₃) :
    (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ) *
      (classicalFDS (t : ℤ) ![n₂, n₃] n₁ + classicalFDS (t : ℤ) ![n₁, n₃] n₂ +
        classicalFDS (t : ℤ) ![n₁, n₂] n₃) =
      -((n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ) *
        (qpfPolyWave ![n₁, n₂, n₃] (fun _ ↦ 1) 0 1 (-(t : ℚ)) : ℂ)) := by
  have hn : ∀ j : Fin 3, 2 ≤ (![n₁, n₂, n₃] : Fin 3 → ℕ) j := fun j ↦ by fin_cases j <;> assumption
  have hcop : Pairwise fun i j : Fin 3 ↦
      Nat.Coprime ((![n₁, n₂, n₃] : Fin 3 → ℕ) i) ((![n₁, n₂, n₃] : Fin 3 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact h12.symm
    · exact absurd rfl hij
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hij
  have htdeg : (t : WithBot ℕ) + (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 3, (![n₁, n₂, n₃] : Fin 3 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, add_zero, Fin.sum_univ_three]
    exact WithBot.coe_lt_coe.mpr (by simp; omega)
  have h := k_dim_reciprocity_pos ![n₁, n₂, n₃] 0 1 hn hcop ht1 htdeg
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eraseFin_zero_three, eraseFin_one_three,
    eraseFin_two_three, ← classicalFDS_eq_genFDS] at h
  rw [h]; ring

/-- **Rademacher Reciprocity (`k = 3`), repaired truncated form (`t = 0`, `main.tex`, line 1195)**:
absorbing `c_2` yields `(2 s' - s + 1) / 2` (repairing the missing factor `1/2`). -/
theorem rademacher_k3_truncated_zero {n₁ n₂ n₃ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) (h3 : 2 ≤ n₃)
    (h12 : Nat.Coprime n₁ n₂) (h13 : Nat.Coprime n₁ n₃) (h23 : Nat.Coprime n₂ n₃) :
    let s : ℂ := (n₁ : ℂ) + (n₂ : ℂ) + (n₃ : ℂ)
    let s' : ℂ := (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ)
    s' * (classicalFDS 0 ![n₂, n₃] n₁ + classicalFDS 0 ![n₁, n₃] n₂ +
        classicalFDS 0 ![n₁, n₂] n₃ + (qpfCoeff ![n₁, n₂, n₃] (fun _ ↦ 1) 1 2 : ℂ)) =
      (2 * s' - s + 1) / 2 := by
  dsimp only
  have h := rademacher_k3_canonical_zero h1 h2 h3 h12 h13 h23
  rw [qpfPolyWave_k3_split (by omega) (by omega) (by omega) 0] at h
  have hn1 : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn3 : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  field_simp [hn1, hn2, hn3] at h ⊢
  linear_combination h

/-- **Rademacher Reciprocity (`k = 3`), repaired truncated form (`1 ≤ t < s`, `main.tex`,
line 1194)**: absorbing `c_2` yields `-(t - 1)(t + 1 - s) / 2` for `1 ≤ t < s = n_1 + n_2 + n_3`
(repairing both the sign and the upper bound `s'` vs `s`). -/
theorem rademacher_k3_truncated_pos {n₁ n₂ n₃ t : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) (h3 : 2 ≤ n₃)
    (h12 : Nat.Coprime n₁ n₂) (h13 : Nat.Coprime n₁ n₃) (h23 : Nat.Coprime n₂ n₃)
    (ht1 : 1 ≤ t) (htlt : t < n₁ + n₂ + n₃) :
    let s : ℂ := (n₁ : ℂ) + (n₂ : ℂ) + (n₃ : ℂ)
    let s' : ℂ := (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ)
    s' * (classicalFDS (t : ℤ) ![n₂, n₃] n₁ + classicalFDS (t : ℤ) ![n₁, n₃] n₂ +
        classicalFDS (t : ℤ) ![n₁, n₂] n₃ + (qpfCoeff ![n₁, n₂, n₃] (fun _ ↦ 1) 1 2 : ℂ)) =
      -(((t : ℂ) - 1) * ((t : ℂ) + 1 - s) / 2) := by
  dsimp only
  have h := rademacher_k3_canonical_pos h1 h2 h3 h12 h13 h23 ht1 htlt
  rw [qpfPolyWave_k3_split (by omega) (by omega) (by omega) (-(t : ℚ))] at h
  have hn1 : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn3 : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  field_simp [hn1, hn2, hn3] at h ⊢
  linear_combination h

/-- **Source erratum counterexample (`main.tex`, lines 1193--1196)**: for
`(n_1, n_2, n_3) = (2, 3, 5)` (`s = 10`, `s' = 30`), the truncated LHS equals
`51/2 ≠ 51 = 2s' - s + 1` at `n = 0`, and `7/2 ≠ -7/2 = (n - 1)(n + 1 - s)/2` at `n = 2`. -/
theorem rademacher_k3_printed_counterexample :
    ((2 : ℂ) * 3 * 5 *
        (classicalFDS 0 ![3, 5] 2 + classicalFDS 0 ![2, 5] 3 + classicalFDS 0 ![2, 3] 5 +
          (qpfCoeff ![2, 3, 5] (fun _ ↦ 1) 1 2 : ℂ)) ≠
        2 * ((2 : ℂ) * 3 * 5) - (2 + 3 + 5) + 1) ∧
    ((2 : ℂ) * 3 * 5 *
        (classicalFDS 2 ![3, 5] 2 + classicalFDS 2 ![2, 5] 3 + classicalFDS 2 ![2, 3] 5 +
          (qpfCoeff ![2, 3, 5] (fun _ ↦ 1) 1 2 : ℂ)) ≠
        ((2 : ℂ) - 1) * ((2 : ℂ) + 1 - (2 + 3 + 5)) / 2) := by
  have h0 := rademacher_k3_truncated_zero (n₁ := 2) (n₂ := 3) (n₃ := 5)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  have h2 := rademacher_k3_truncated_pos (n₁ := 2) (n₂ := 3) (n₃ := 5) (t := 2)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)
  dsimp only at h0 h2
  norm_num at h0 h2
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℂ) * 3 * 5 = 30 by norm_num, h0]; norm_num
  · rw [show (2 : ℂ) * 3 * 5 = 30 by norm_num, h2]; norm_num

end Papers.arxiv_2104_10989
