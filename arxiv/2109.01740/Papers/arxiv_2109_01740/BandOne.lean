module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly V. Kocharovsky, Vladimir V.
   Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov, "Exact recursive calculation of
   circulant permanents: A band of different diagonals inside a uniform matrix",
   arXiv:2109.01740 (v1), https://arxiv.org/abs/2109.01740, DOI:
   https://doi.org/10.3390/e23111423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01740.DefectExpansion
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Combinatorics.Derangements.Analytic
public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.Derangements.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulant Permanents with One Any-Value Diagonal (`k = 1`) and Rencontres Numbers

Formalization of Section 4 (`The permanent of a uniform circulant matrix with one any-value
diagonal (k=1) and the rencontres numbers`, lines 174–271) of Kocharovsky, Kocharovsky,
Martyanov, and Tarasov, *Exact recursive calculation of circulant permanents: A band of different
diagonals inside a uniform matrix* (`arXiv:2109.01740v1`).

## Main declarations

* `diag1Tuple`, `C1`, `C1ColOne`: shorthand for the `k = 1` band tuple `(c₀)`, the circulant
  permanent `C_n = per Circ(c₀, 1, ..., 1)`, and the unity-column defect permanent `C^{(1)}_{n+1}`
  (``).
* `C1_succ_eq_add_sumColOnes`, `sumColOnes_bandCirc_diag1Tuple_eq`, `C1ColOne_eq`,
  `C1_recurrence_second_order`, `C1_recurrence_first_order`, `proposition_1_recurrence`:
  Laplace expansion, defect identity, second-order recurrence, and first-order recurrence
  `C_n - n C_{n-1} = (c₀ - 1)^n` (Proposition 1, ``, ``,
  ``, ``).
* `upperIncompleteGammaInt`, `upperIncompleteGammaInt_succ`,
  `C1_eq_exp_mul_upperIncompleteGammaInt`, `C1_eq_exp_mul_upperIncompleteGamma`:
  the upper incomplete Gamma integral `∫_x^∞ t^n e^{-t} dt` on all of `ℝ` and the exact formula
  `C_n = e^{c₀ - 1} Γ(n + 1, c₀ - 1)` (``, ``).
* `C1_eq_factorial_mul_sum`, `C1_eq_sum_rencontres`: polynomial representations in `c₀ - 1` and
  in `c₀` (Remark 1.1, ``).
* `rencontres`, `C1_zero_eq_numDerangements`, `numDerangements_eq_factorial_mul_sum`,
  `numDerangements_eq_round_factorial_div_exp`, `C1_zero_eq_round_factorial_div_exp`,
  `numDerangements_zero_ne_round_factorial_div_exp`,
  `numDerangements_eq_exp_mul_upperIncompleteGammaInt`, `numDerangements_eq_integral`,
  `rencontres_eq_factorial_div`: derangement and rencontres identities (Remark 1.2,
  ``, ``, ``; `\lfloor n!/e \rceil`
  requires `1 ≤ n`).
* `rescaledDiag1`, `perm_rescaledDiag1_eq_upperIncompleteGammaInt`,
  `perm_rescaledDiag1_eq_sum_rencontres`, `perm_rescaledDiag1_eq_integral`, `perm_allOnesMat`:
  off-diagonal rescaling `C'_n` and the `k = 0` all-ones permanent `per J = n!` (Remarks 1.3–1.5,
  ``, ``, ``).

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 174–271):
* `` (line 188): `diag1Tuple`, `C1`, `C1ColOne`, `bandCirc_diag1Tuple_apply`.
* `` (line 193): `C1_recurrence_second_order`, `proposition_1_recurrence`.
* `` & `` (lines 198, 203): `upperIncompleteGammaInt`,
  `C1_eq_exp_mul_upperIncompleteGammaInt`, `C1_eq_exp_mul_upperIncompleteGamma`.
* `` & `` (lines 208, 213): `C1_succ_eq_add_sumColOnes`,
  `sumColOnes_bandCirc_diag1Tuple_eq`, `C1ColOne_eq`.
* `` (line 218): `C1_recurrence_first_order`.
* `` (Remark 1.1, line 225): `C1_eq_factorial_mul_sum`,
  `C1_eq_sum_rencontres`.
* ``, ``, `` (Remark 1.2, lines 232–242):
  `rencontres`, `C1_zero_eq_numDerangements`, `numDerangements_eq_factorial_mul_sum`,
  `numDerangements_eq_round_factorial_div_exp`, `C1_zero_eq_round_factorial_div_exp`,
  `numDerangements_eq_exp_mul_upperIncompleteGammaInt`, `numDerangements_eq_integral`,
  `rencontres_eq_factorial_div`.
* `` & `` (Remark 1.3, lines 256, 261): `rescaledDiag1`,
  `perm_rescaledDiag1_eq_upperIncompleteGammaInt`.
* `` (Remark 1.4, line 268): `perm_rescaledDiag1_eq_sum_rencontres`,
  `perm_rescaledDiag1_eq_integral`.
* Remark 1.5 (line 270): `perm_allOnesMat`, `upperIncompleteGammaInt_zero_right`.

## Formalization Notes

* In Remark 1.4, Eq. (``, line 266), the paper prints
  `\sum_{j=0}^n D_{n,j} c^j c_0^{n-j} = \int_0^\infty (c - c_0 + c t)^n e^{-t} dt`.
  A permutation with `j` fixed points contributes `j` diagonal entries `c_0` and `n - j`
  off-diagonal entries `c`, so the monomial is `c^{n-j} c_0^j`
  (`perm_rescaledDiag1_eq_sum_rencontres`), and the shift `u = c_0 / c - 1 + t` gives
  integrand `(c_0 - c + c t)^n e^{-t}` (`perm_rescaledDiag1_eq_integral`, matching
  `(t - 1)^n e^{-t}` in Eq. (``) at `c_0 = 0, c = 1`). Both slips are
  witnessed at `n = 1, c_0 = 0, c = 1` in `remark_1_4_counterexample_n1`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2109_01740

/-! ### Shorthand for `k = 1` and base evaluations -/

section DefinitionsK1

/-- The `1`-tuple `(c₀)` specifying a single any-value main diagonal (``). -/
@[expose] def diag1Tuple {R : Type*} (c₀ : R) : Fin 1 → R :=
  fun _ ↦ c₀

theorem diag1Tuple_def {R : Type*} (c₀ : R) (i : Fin 1) :
    diag1Tuple c₀ i = c₀ := rfl

@[simp]
theorem diag1Tuple_apply {R : Type*} (c₀ : R) (i : Fin 1) :
    diag1Tuple c₀ i = c₀ := rfl

/-- Entry formula `(C)_p^q = c₀` if `p = q` and `1` if `p ≠ q` for `k = 1` (``). -/
theorem bandCirc_diag1Tuple_apply {R : Type*} [One R] {n : ℕ} (c₀ : R) (p q : Fin n) :
    bandCirc (n := n) (diag1Tuple c₀) p q = if p = q then c₀ else 1 := by
  rcases n with _ | n
  · exact Fin.elim0 p
  · simp only [bandCirc_apply, bandRow_def, diag1Tuple_apply]
    have hiff : (q - p).1 < 1 ↔ p = q := by
      constructor
      · intro h
        have h0 : q - p = 0 := Fin.ext (Nat.lt_one_iff.1 h)
        exact (sub_eq_zero.1 h0).symm
      · rintro rfl
        simp
    by_cases hpq : p = q
    · rw [dite_eq_left (hiff.2 hpq), ite_eq_left hpq]
    · rw [dite_eq_right (fun h ↦ hpq (hiff.1 h)), ite_eq_right hpq]

/-- Setting `c₀ = 1` in `bandCirc (diag1Tuple c₀)` recovers the all-ones matrix `J`. -/
theorem bandCirc_diag1Tuple_one {R : Type*} [One R] (n : ℕ) :
    bandCirc (n := n) (diag1Tuple (1 : R)) = allOnesMat R n := by
  ext p q
  rw [bandCirc_diag1Tuple_apply]
  simp

/-- Permanent `C_n = per Circ(c₀, 1, ..., 1)` of the `n × n` uniform circulant matrix with a
single any-value diagonal `c₀` (``). -/
@[expose] def C1 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) : R :=
  perm (bandCirc (n := n) (diag1Tuple c₀))

theorem C1_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) :
    C1 n c₀ = perm (bandCirc (n := n) (diag1Tuple c₀)) := rfl

/-- Permanent `C^{(1)}_{n + 1}` of the `(n + 1) × (n + 1)` matrix obtained from
`bandCirc (diag1Tuple c₀)` by replacing column `0` with all ones (``). -/
@[expose] def C1ColOne {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) : R :=
  perm (colOnes (bandCirc (n := n + 1) (diag1Tuple c₀)) 0)

theorem C1ColOne_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) :
    C1ColOne n c₀ = perm (colOnes (bandCirc (n := n + 1) (diag1Tuple c₀)) 0) := rfl

@[simp]
theorem C1_zero {R : Type*} [CommSemiring R] (c₀ : R) : C1 0 c₀ = 1 := by
  simp [C1_def]

@[simp]
theorem C1_one {R : Type*} [CommSemiring R] (c₀ : R) : C1 1 c₀ = c₀ := by
  rw [C1_def, perm_fin_one, bandCirc_diag1Tuple_apply]
  simp

/-- Base value `C_2(c₀) = c₀ ^ 2 + 1`. -/
theorem C1_two {R : Type*} [CommSemiring R] (c₀ : R) : C1 2 c₀ = c₀ ^ 2 + 1 := by
  rw [C1_def, perm_fin_two, bandCirc_diag1Tuple_apply, bandCirc_diag1Tuple_apply,
    bandCirc_diag1Tuple_apply, bandCirc_diag1Tuple_apply]
  simp [sq]

end DefinitionsK1

/-! ### Recurrence relations (Proposition 1) -/

section Proposition1

private lemma minor1_bandCirc_diag1Tuple_zero_zero {R : Type*} [One R] (n : ℕ) (c₀ : R) :
    minor1 (bandCirc (n := n + 1) (diag1Tuple c₀)) 0 0 =
      bandCirc (n := n) (diag1Tuple c₀) := by
  ext r c
  rw [minor1_apply, bandCirc_diag1Tuple_apply, bandCirc_diag1Tuple_apply]
  simp

private lemma cycleRange_symm_zero_fin {m : ℕ} (l : Fin (m + 1)) :
    l.cycleRange.symm 0 = l :=
  (Equiv.symm_apply_eq _).2 (Fin.cycleRange_self l).symm

private lemma cycleRange_symm_succ_fin {m : ℕ} (l : Fin (m + 1)) (k : Fin m) :
    l.cycleRange.symm k.succ = l.succAbove k := by
  refine (Equiv.symm_apply_eq _).2 ?_
  by_cases hlt : k.castSucc < l
  · rw [Fin.succAbove_of_castSucc_lt l k hlt, Fin.cycleRange_of_lt hlt]
    ext
    have hk := k.isLt
    have hl := l.isLt
    rw [Fin.lt_def, Fin.val_castSucc] at hlt
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega),
      Fin.val_castSucc, Fin.val_succ]
  · have hge : l ≤ k.castSucc := not_lt.1 hlt
    have hgt : l < k.succ := by
      rw [Fin.le_def, Fin.val_castSucc] at hge
      rw [Fin.lt_def, Fin.val_succ]
      omega
    rw [Fin.succAbove_of_le_castSucc l k hge, Fin.cycleRange_of_gt hgt]

private lemma succAbove_succ_succ {m : ℕ} (l : Fin (m + 1)) (k : Fin m) :
    l.succ.succAbove k.succ = (l.succAbove k).succ := by
  by_cases hlt : k.castSucc < l
  · have hlt' : k.succ.castSucc < l.succ := by
      rw [Fin.lt_def] at hlt ⊢
      simpa using Nat.succ_lt_succ hlt
    rw [Fin.succAbove_of_castSucc_lt l k hlt, Fin.succAbove_of_castSucc_lt l.succ k.succ hlt']
    rfl
  · have hge : l ≤ k.castSucc := not_lt.1 hlt
    have hge' : l.succ ≤ k.succ.castSucc := by
      rw [Fin.le_def] at hge ⊢
      simpa using Nat.succ_le_succ hge
    rw [Fin.succAbove_of_le_castSucc l k hge, Fin.succAbove_of_le_castSucc l.succ k.succ hge']

private lemma perm_minor1_bandCirc_diag1Tuple_zero_succ {R : Type*} [CommSemiring R]
    {n : ℕ} (c₀ : R) (l : Fin n) :
    perm (minor1 (bandCirc (n := n + 1) (diag1Tuple c₀)) 0 l.succ) =
      perm (colOnes (bandCirc (n := n) (diag1Tuple c₀)) l) := by
  rcases n with _ | m
  · exact Fin.elim0 l
  · let σ : Equiv.Perm (Fin (m + 1)) := l.cycleRange.symm
    have hmat :
        (colOnes (bandCirc (n := m + 1) (diag1Tuple c₀)) l).submatrix id σ =
          minor1 (bandCirc (n := m + 1 + 1) (diag1Tuple c₀)) 0 l.succ := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, minor1_apply, Fin.succAbove_zero, σ]
      refine Fin.cases ?_ (fun k ↦ ?_) c
      · have h0 : l.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos l)
        rw [cycleRange_symm_zero_fin, colOnes_apply_self, h0, bandCirc_diag1Tuple_apply,
          ite_eq_right (Fin.succ_ne_zero r)]
      · rw [cycleRange_symm_succ_fin,
          colOnes_apply_ne _ _ (Fin.succAbove_ne l k),
          bandCirc_diag1Tuple_apply, succAbove_succ_succ, bandCirc_diag1Tuple_apply]
        simp only [Fin.succ_inj]
    rw [← hmat, ← perm_transpose, Matrix.transpose_submatrix, perm_def,
      Matrix.permanent_permute_cols, ← perm_def, perm_transpose]

/-- Eq. (``): Laplace expansion of `C_{n+1}` along row `0` yields
`C_{n+1} = c₀ C_n + C_{(n+1)}`. -/
theorem C1_succ_eq_add_sumColOnes {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) :
    C1 (n + 1) c₀ =
      c₀ * C1 n c₀ + sumColOnes (fun m ↦ bandCirc (n := m) (diag1Tuple c₀)) (n + 1) := by
  rw [C1_def, perm_succ_row_zero, Fin.sum_univ_succ]
  congr 1
  · rw [bandCirc_diag1Tuple_apply, ite_eq_left rfl, minor1_bandCirc_diag1Tuple_zero_zero, C1_def]
  · rw [sumColOnes_def, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [bandCirc_diag1Tuple_apply, ite_eq_right (Fin.succ_ne_zero l).symm, one_mul,
      perm_minor1_bandCirc_diag1Tuple_zero_succ]

/-- First identity of Eq. (``): `C_{(n+2)} = (n + 1) C^{(1)}_{n+1}`. -/
theorem sumColOnes_bandCirc_diag1Tuple_eq {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) :
    sumColOnes (fun m ↦ bandCirc (n := m) (diag1Tuple c₀)) (n + 2) =
      ((n + 1 : ℕ) : R) * C1ColOne n c₀ := by
  have h := sumColOnes_circulant_eq (fun m ↦ bandRow (n := m) (diag1Tuple c₀)) (n := n + 2)
    (by omega)
  simpa [bandCirc_def, C1ColOne_def] using h

/-- Second identity of Eq. (``): evaluating `C^{(1)}_{n+1}` via Lemma 1 gives
`C^{(1)}_{n+1} = C_{n+1} + (1 - c₀) C_n`. -/
theorem C1ColOne_eq {R : Type*} [CommRing R] (n : ℕ) (c₀ : R) :
    C1ColOne n c₀ = C1 (n + 1) c₀ + (1 - c₀) * C1 n c₀ := by
  let M := bandCirc (n := n + 1) (diag1Tuple c₀)
  let M' := colOnes M 0
  have hcol : ∀ p q : Fin (n + 1), q ≠ 0 → M' p q = M p q :=
    fun p q hq ↦ colOnes_apply_ne M p hq
  rw [C1ColOne_def, perm_eq_add_sum_col_defect M M' 0 hcol, Fin.sum_univ_succ]
  have htail :
      (∑ r : Fin n, (M' r.succ 0 - M r.succ 0) * perm (minor1 M r.succ 0)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h1 : M' r.succ 0 = 1 := colOnes_apply_self M r.succ 0
    have h0 : M r.succ 0 = 1 := by
      simpa [M] using bandCirc_diag1Tuple_apply c₀ r.succ (0 : Fin (n + 1))
    rw [h1, h0, sub_self, zero_mul]
  rw [htail, add_zero]
  have h00 : M' 0 0 = 1 := colOnes_apply_self M 0 0
  have hM00 : M 0 0 = c₀ := by
    simpa [M] using bandCirc_diag1Tuple_apply c₀ (0 : Fin (n + 1)) (0 : Fin (n + 1))
  rw [h00, hM00]
  dsimp [M]
  rw [minor1_bandCirc_diag1Tuple_zero_zero, C1_def, C1_def]

/-- First-order recurrence (``, step form):
`C_{n+1} - (n + 1) C_n = (c₀ - 1)^{n+1}` for all `n : ℕ`. -/
theorem C1_succ_sub_mul {R : Type*} [CommRing R] (n : ℕ) (c₀ : R) :
    C1 (n + 1) c₀ - ((n + 1 : ℕ) : R) * C1 n c₀ = (c₀ - 1) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [pow_one]
  | succ n ih =>
    have hstep :
        C1 (n + 2) c₀ =
          ((n + 2 : ℕ) : R) * C1 (n + 1) c₀ +
            (c₀ - 1) * (C1 (n + 1) c₀ - ((n + 1 : ℕ) : R) * C1 n c₀) := by
      rw [C1_succ_eq_add_sumColOnes, sumColOnes_bandCirc_diag1Tuple_eq, C1ColOne_eq]
      push_cast
      ring
    calc
      C1 (n + 2) c₀ - ((n + 2 : ℕ) : R) * C1 (n + 1) c₀
        = (c₀ - 1) * (C1 (n + 1) c₀ - ((n + 1 : ℕ) : R) * C1 n c₀) := by linear_combination hstep
      _ = (c₀ - 1) * (c₀ - 1) ^ (n + 1) := by rw [ih]
      _ = (c₀ - 1) ^ (n + 2) := by rw [← pow_succ']

/-- Second-order recurrence of Proposition 1 (``, first part):
`C_n = n C_{n-1} + (c₀ - 1) (C_{n-1} - (n - 1) C_{n-2})` for `2 ≤ n`. -/
theorem C1_recurrence_second_order {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ : R) :
    C1 n c₀ =
      (n : R) * C1 (n - 1) c₀ +
        (c₀ - 1) * (C1 (n - 1) c₀ - ((n - 1 : ℕ) : R) * C1 (n - 2) c₀) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [C1_succ_eq_add_sumColOnes, sumColOnes_bandCirc_diag1Tuple_eq, C1ColOne_eq]
  push_cast
  ring

/-- First-order recurrence of Proposition 1 (`` & ``):
`C_n - n C_{n-1} = (c₀ - 1)^n` for `1 ≤ n`. -/
theorem C1_recurrence_first_order {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (c₀ : R) :
    C1 n c₀ - (n : R) * C1 (n - 1) c₀ = (c₀ - 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using C1_succ_sub_mul m c₀

/-- Combined recurrence statement of Proposition 1 (``). -/
theorem proposition_1_recurrence {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ : R) :
    C1 n c₀ =
      (n : R) * C1 (n - 1) c₀ +
        (c₀ - 1) * (C1 (n - 1) c₀ - ((n - 1 : ℕ) : R) * C1 (n - 2) c₀) ∧
      C1 n c₀ - (n : R) * C1 (n - 1) c₀ = (c₀ - 1) ^ n :=
  ⟨C1_recurrence_second_order hn c₀, C1_recurrence_first_order (by omega) c₀⟩

end Proposition1

/-! ### Upper incomplete Gamma integral representation (``, ``) -/

section GammaRepresentation

/-- The upper incomplete Gamma integral `Γ(n + 1, x) = ∫_x^∞ t^n e^{-t} dt` defined for all
`n : ℕ` and all real `x : ℝ`, including negative arguments (``). -/
@[expose] noncomputable def upperIncompleteGammaInt (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi x, t ^ n * Real.exp (-t)

theorem upperIncompleteGammaInt_def (n : ℕ) (x : ℝ) :
    upperIncompleteGammaInt n x = ∫ t in Ioi x, t ^ n * Real.exp (-t) := rfl

/-- For every `n : ℕ` and every `x : ℝ`, `t ↦ t^n e^{-t}` is integrable on `(x, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Ioi x) := by
  let a : ℝ := max x 1
  have ha1 : 1 ≤ a := le_max_right x 1
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have htail : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Ioi a) := by
    refine (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := (n + 1 : ℝ)) ha0).congr_fun ?_
      measurableSet_Ioi
    intro t (ht : a < t)
    have ht0 : 0 ≤ t := (ha0.trans ht).le
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hcomp : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Icc x a) :=
    ((continuous_pow n).mul (Real.continuous_exp.comp continuous_neg)).integrableOn_Icc
  refine (hcomp.union htail).mono_set fun t (ht : x < t) ↦ ?_
  exact (le_or_gt t a).elim (fun h ↦ Or.inl ⟨ht.le, h⟩) Or.inr

private lemma tendsto_pow_mul_exp_neg_atTop (n : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-u)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ u ^ (n : ℝ) * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [one_mul, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) 1 zero_lt_one
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [Real.rpow_natCast]

/-- Base case `Γ(1, x) = ∫_x^∞ e^{-t} dt = e^{-x}` for all `x : ℝ`. -/
theorem upperIncompleteGammaInt_zero (x : ℝ) :
    upperIncompleteGammaInt 0 x = Real.exp (-x) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi x) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_mul_exp_neg_Ioi 0 x
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (-(-Real.exp (-t))) t := h1.neg
    rwa [neg_neg] at h2
  have htend : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [upperIncompleteGammaInt_def]
  simp only [pow_zero, one_mul, zero_sub, neg_neg] at hftc ⊢
  exact hftc

/-- Integration by parts for Eq. (``):
`Γ(n + 2, x) = x^{n+1} e^{-x} + (n + 1) Γ(n + 1, x)` for all `n : ℕ` and `x : ℝ`. -/
theorem upperIncompleteGammaInt_succ (n : ℕ) (x : ℝ) :
    upperIncompleteGammaInt (n + 1) x =
      x ^ (n + 1) * Real.exp (-x) + ((n + 1 : ℕ) : ℝ) * upperIncompleteGammaInt n x := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (n + 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_pow_mul_exp_neg_Ioi (n + 1) x
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Ioi x) :=
    integrableOn_pow_mul_exp_neg_Ioi n x
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ -(u ^ (n + 1) * Real.exp (-u)))
      (t ^ (n + 1) * Real.exp (-t) - ((n + 1 : ℕ) : ℝ) * (t ^ n * Real.exp (-t))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
      simpa using hasDerivAt_pow (n + 1) t
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert (h1.mul h2).neg using 1
    ring
  have htend : Tendsto (fun u : ℝ ↦ -(u ^ (n + 1) * Real.exp (-u))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop (n + 1)).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul _)) htend
  rw [integral_sub hint1 (hint0.const_mul _), integral_const_mul, zero_sub, neg_neg] at hftc
  rw [upperIncompleteGammaInt_def, upperIncompleteGammaInt_def]
  linarith

/-- Bridge to PaperLib's `Real.upperIncompleteGamma` when `0 ≤ x`. -/
theorem upperIncompleteGammaInt_eq_upperIncompleteGamma {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGammaInt n x = Real.upperIncompleteGamma (n + 1 : ℕ) x := by
  rw [upperIncompleteGammaInt_def, Real.upperIncompleteGamma_eq_integral hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  have ht0 : 0 ≤ t := hx.trans ht.le
  rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]

/-- Eq. (``): exact closed-form expression for `C_n` for all `n : ℕ` and all
`c₀ : ℝ`, `C_n = e^{c₀ - 1} Γ(n + 1, c₀ - 1)`. -/
theorem C1_eq_exp_mul_upperIncompleteGammaInt (n : ℕ) (c₀ : ℝ) :
    C1 n c₀ = Real.exp (c₀ - 1) * upperIncompleteGammaInt n (c₀ - 1) := by
  induction n with
  | zero =>
    rw [C1_zero, upperIncompleteGammaInt_zero, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  | succ n ih =>
    have hrec : C1 (n + 1) c₀ = ((n + 1 : ℕ) : ℝ) * C1 n c₀ + (c₀ - 1) ^ (n + 1) := by
      linarith [C1_succ_sub_mul n c₀]
    rw [hrec, ih, upperIncompleteGammaInt_succ, mul_add]
    have hexp :
        Real.exp (c₀ - 1) * ((c₀ - 1) ^ (n + 1) * Real.exp (-(c₀ - 1))) = (c₀ - 1) ^ (n + 1) := by
      calc
        Real.exp (c₀ - 1) * ((c₀ - 1) ^ (n + 1) * Real.exp (-(c₀ - 1)))
          = (c₀ - 1) ^ (n + 1) * (Real.exp (c₀ - 1) * Real.exp (-(c₀ - 1))) := by ring
        _ = (c₀ - 1) ^ (n + 1) * Real.exp ((c₀ - 1) + -(c₀ - 1)) := by rw [Real.exp_add]
        _ = (c₀ - 1) ^ (n + 1) := by simp
    rw [hexp]
    ring

/-- Eq. (``) via `Real.upperIncompleteGamma` in the nonnegative regime `1 ≤ c₀`. -/
theorem C1_eq_exp_mul_upperIncompleteGamma (n : ℕ) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) :
    C1 n c₀ = Real.exp (c₀ - 1) * Real.upperIncompleteGamma (n + 1 : ℕ) (c₀ - 1) := by
  rw [C1_eq_exp_mul_upperIncompleteGammaInt,
    upperIncompleteGammaInt_eq_upperIncompleteGamma (sub_nonneg.2 hc₀)]

end GammaRepresentation

/-! ### Polynomial, derangement, and rencontres identities (Remarks 1.1–1.2) -/

section Remarks11And12

/-- Remark 1.1 (``, second representation): Taylor expansion in powers of
`c₀ - 1` over any characteristic-zero field `K`,
`C_n = n! ∑_{j=0}^n (c₀ - 1)^j / j!`. -/
theorem C1_eq_factorial_mul_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) (c₀ : K) :
    C1 n c₀ = (n.factorial : K) * ∑ j ∈ Finset.range (n + 1), (c₀ - 1) ^ j / (j.factorial : K) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hrec : C1 (n + 1) c₀ = ((n + 1 : ℕ) : K) * C1 n c₀ + (c₀ - 1) ^ (n + 1) :=
      sub_eq_iff_eq_add'.1 (C1_succ_sub_mul n c₀)
    have hfac : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))
    have hfac_cast : (((n + 1).factorial : ℕ) : K) = ((n + 1 : ℕ) : K) * (n.factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hrec, Finset.sum_range_succ, mul_add, mul_div_cancel₀ _ hfac, hfac_cast, ih]
    ring

/-- Remark 1.1 prose identity: finite Taylor expansion `e^x Γ(n + 1, x) = n! ∑_{j=0}^n x^j / j!`
for all `n : ℕ` and `x : ℝ`. -/
theorem exp_mul_upperIncompleteGammaInt_eq_sum (n : ℕ) (x : ℝ) :
    Real.exp x * upperIncompleteGammaInt n x =
      (n.factorial : ℝ) * ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ) := by
  have h := C1_eq_exp_mul_upperIncompleteGammaInt n (x + 1)
  rw [add_sub_cancel_right] at h
  rw [← h, C1_eq_factorial_mul_sum (K := ℝ) n (x + 1), add_sub_cancel_right]

/-- Rencontres number `D_{n, k}`, counting permutations of `{1, ..., n}` with `k` fixed points
(``). -/
@[expose] def rencontres (n k : ℕ) : ℕ :=
  Nat.rencontreNumber n k

theorem rencontres_def (n k : ℕ) :
    rencontres n k = n.choose k * numDerangements (n - k) :=
  Nat.rencontreNumber_eq_choose_mul_numDerangements n k

@[simp]
theorem rencontres_eq_rencontreNumber (n k : ℕ) :
    rencontres n k = Nat.rencontreNumber n k := rfl

/-- Rencontres specialization `D_{n, 0} = !n` (`numDerangements n`). -/
theorem rencontres_zero (n : ℕ) :
    rencontres n 0 = numDerangements n :=
  Nat.rencontreNumber_zero n

/-- Remark 1.1 (``, first representation): expansion of `C_n` as a
polynomial in `c₀` with coefficients `P_j = D_{n, j}` over any commutative semiring `R`,
`C_n = ∑_{j=0}^n D_{n, j} c₀^j`. -/
theorem C1_eq_sum_rencontres {R : Type*} [CommSemiring R] (n : ℕ) (c₀ : R) :
    C1 n c₀ = ∑ j ∈ Finset.range (n + 1), (rencontres n j : R) * c₀ ^ j := by
  rw [C1_def, perm_eq_sum_perm_row]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ p : Fin n, bandCirc (n := n) (diag1Tuple c₀) p (σ p)) = c₀ ^ σ.fixedPointCount := by
    intro σ
    have hterm : ∀ p : Fin n,
        bandCirc (n := n) (diag1Tuple c₀) p (σ p) =
          if p ∈ σ.fixedPointFinset then c₀ else 1 := by
      intro p
      by_cases hp : σ p = p
      · have hp' : p ∈ σ.fixedPointFinset := Equiv.Perm.mem_fixedPointFinset_iff.2 hp
        rw [bandCirc_diag1Tuple_apply, ite_eq_left hp.symm, ite_eq_left hp']
      · have hp' : p ∉ σ.fixedPointFinset := by rwa [Equiv.Perm.mem_fixedPointFinset_iff]
        rw [bandCirc_diag1Tuple_apply, ite_eq_right (Ne.symm hp), ite_eq_right hp']
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rfl
  simp_rw [hprod]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      σ.fixedPointCount ∈ Finset.range (n + 1) := by
    intro σ _
    rw [Finset.mem_range]
    have hle := σ.fixedPointCount_le_card
    rw [Fintype.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = j),
        c₀ ^ σ.fixedPointCount) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = j), c₀ ^ j := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.1 hσ).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hfilt :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = j) =
        Equiv.Perm.rencontres (Fin n) j := by
    ext σ
    simp [Equiv.Perm.mem_rencontres_iff]
  rw [hfilt, Nat.card_rencontres_fin, rencontres_eq_rencontreNumber]

/-- Remark 1.2 (``): setting `c₀ = 0` yields the number of derangements
`D_{n, 0} = !n = C_n|_{c₀=0} = P_0`. -/
theorem C1_zero_eq_numDerangements (n : ℕ) :
    C1 n (0 : ℕ) = numDerangements n := by
  rw [C1_eq_sum_rencontres, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.2 (Nat.succ_pos n)))

/-- Remark 1.2 (``): `C_n(0)` equals `Fintype.card (derangements (Fin n))`. -/
theorem C1_zero_eq_card_derangements (n : ℕ) :
    C1 n (0 : ℕ) = Fintype.card (derangements (Fin n)) := by
  rw [C1_zero_eq_numDerangements, card_derangements_fin_eq_numDerangements]

/-- Remark 1.2 (``) over any commutative semiring `R`. -/
theorem C1_zero_diag {R : Type*} [CommSemiring R] (n : ℕ) :
    C1 n (0 : R) = (numDerangements n : R) := by
  rw [C1_eq_sum_rencontres, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.2 (Nat.succ_pos n)))

private lemma indicator_Ioi_zero_comp_add (g : ℝ → ℝ) (a : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (t + a)) =
      fun t : ℝ ↦ (Ioi a).indicator g (t + a) := by
  ext t
  by_cases ht : (0 : ℝ) < t
  · have hta : a < t + a := by linarith
    rw [indicator_of_mem (mem_Ioi.2 ht), indicator_of_mem (mem_Ioi.2 hta)]
  · have hta : ¬ a < t + a := by linarith
    rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
      indicator_of_notMem (show t + a ∉ Ioi a from hta)]

private lemma integral_Ioi_zero_comp_add (g : ℝ → ℝ) (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), g (t + a) = ∫ u in Ioi a, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add]
  exact integral_add_right_eq_self ((Ioi a).indicator g) a

/-- Remark 1.2 (``, alternating sum):
`D_{n, 0} = n! ∑_{j=0}^n (-1)^j / j!`. -/
theorem numDerangements_eq_factorial_mul_sum (n : ℕ) :
    (numDerangements n : ℝ) =
      (n.factorial : ℝ) * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) :=
  Nat.numDerangements_eq_factorial_mul_altSum_real n

/-- Remark 1.2 (``, nearest integer for `1 ≤ n`): `D_{n, 0} = ⌊n! / e⌉`. -/
theorem numDerangements_eq_round_factorial_div_exp {n : ℕ} (hn : 1 ≤ n) :
    (numDerangements n : ℤ) = round ((n.factorial : ℝ) / Real.exp 1) :=
  (Nat.round_factorial_div_exp_eq_numDerangements hn).symm

/-- Remark 1.2 (``, nearest integer for `1 ≤ n`):
`C_n(0) = ⌊n! / e⌉`. -/
theorem C1_zero_eq_round_factorial_div_exp {n : ℕ} (hn : 1 ≤ n) :
    C1 n (0 : ℤ) = round ((n.factorial : ℝ) / Real.exp 1) := by
  rw [C1_zero_diag, numDerangements_eq_round_factorial_div_exp hn]

/-- Boundary check at `n = 0` for Remark 1.2 (``): `D_{0, 0} = 1` whereas
`⌊0! / e⌉ = 0`, so `1 ≤ n` is sharp for `D_{n, 0} = ⌊n! / e⌉`. -/
theorem numDerangements_zero_ne_round_factorial_div_exp :
    (numDerangements 0 : ℤ) ≠ round ((Nat.factorial 0 : ℝ) / Real.exp 1) :=
  Nat.round_factorial_zero_div_exp_ne_numDerangements.symm

/-- Remark 1.2 (``, upper incomplete Gamma form):
`D_{n, 0} = e^{-1} Γ(n + 1, -1)`. -/
theorem numDerangements_eq_exp_mul_upperIncompleteGammaInt (n : ℕ) :
    (numDerangements n : ℝ) = Real.exp (-1) * upperIncompleteGammaInt n (-1) := by
  have h := C1_eq_exp_mul_upperIncompleteGammaInt n 0
  rw [C1_zero_diag] at h
  simpa using h

/-- Remark 1.2 (``, Laplace integral form):
`D_{n, 0} = ∫_0^∞ (t - 1)^n e^{-t} dt`. -/
theorem numDerangements_eq_integral (n : ℕ) :
    (numDerangements n : ℝ) = ∫ t in Ioi (0 : ℝ), (t - 1) ^ n * Real.exp (-t) := by
  rw [numDerangements_eq_exp_mul_upperIncompleteGammaInt, upperIncompleteGammaInt_def,
    ← integral_Ioi_zero_comp_add (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (-1), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← sub_eq_add_neg, ← mul_assoc, mul_comm (Real.exp (-1)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Remark 1.2 (``, natural-number factorial form for `k ≤ n`):
`D_{n, k} = (n! / (k! (n - k)!)) D_{n - k, 0}`. -/
theorem rencontres_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    rencontres n k = n.factorial / (k.factorial * (n - k).factorial) * numDerangements (n - k) := by
  rw [rencontres_def, Nat.choose_eq_factorial_div_factorial hk]

/-- Remark 1.2 (``, real-division form for `k ≤ n`). -/
theorem rencontres_eq_factorial_div_real {n k : ℕ} (hk : k ≤ n) :
    (rencontres n k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
        (numDerangements (n - k) : ℝ) := by
  rw [rencontres_def, Nat.cast_mul]
  congr 1
  have hden : ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - k)))
  rw [eq_div_iff hden, ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

end Remarks11And12

/-! ### Off-diagonal rescaling `c` and the `k = 0` uniform case (Remarks 1.3–1.5) -/

section Remarks13To15

/-- Circulant `n × n` matrix `C'` with diagonal entries `c₀` and off-diagonal entries `c`
(``). -/
@[expose] def rescaledDiag1 {R : Type*} (n : ℕ) (c₀ c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun p q ↦ if p = q then c₀ else c

theorem rescaledDiag1_def {R : Type*} (n : ℕ) (c₀ c : R) (p q : Fin n) :
    rescaledDiag1 n c₀ c p q = if p = q then c₀ else c := rfl

@[simp]
theorem rescaledDiag1_apply_diag {R : Type*} (n : ℕ) (c₀ c : R) (p : Fin n) :
    rescaledDiag1 n c₀ c p p = c₀ :=
  ite_eq_left rfl

@[simp]
theorem rescaledDiag1_apply_offDiag {R : Type*} (n : ℕ) (c₀ c : R) {p q : Fin n} (hpq : p ≠ q) :
    rescaledDiag1 n c₀ c p q = c :=
  ite_eq_right hpq

/-- Rescaling identity over a field `K`: for `c ≠ 0`, `per C'_n = c^n C_n(c₀ / c)`. -/
theorem perm_rescaledDiag1_eq_mul_C1 {K : Type*} [Field K] (n : ℕ) (c₀ : K) {c : K} (hc : c ≠ 0) :
    perm (rescaledDiag1 n c₀ c) = c ^ n * C1 n (c₀ / c) := by
  have hmat : rescaledDiag1 n c₀ c = c • bandCirc (n := n) (diag1Tuple (c₀ / c)) := by
    ext p q
    simp only [rescaledDiag1_def, Matrix.smul_apply, bandCirc_diag1Tuple_apply, smul_eq_mul]
    split_ifs
    · exact (mul_div_cancel₀ c₀ hc).symm
    · exact (mul_one c).symm
  rw [hmat, perm_def, Matrix.permanent_smul, Fintype.card_fin, ← perm_def, C1_def]

/-- Remark 1.3 (``): for `c ≠ 0`,
`C'_n = c^n e^{c₀ / c - 1} Γ(n + 1, c₀ / c - 1)`. -/
theorem perm_rescaledDiag1_eq_upperIncompleteGammaInt (n : ℕ) (c₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    perm (rescaledDiag1 n c₀ c) =
      c ^ n * Real.exp (c₀ / c - 1) * upperIncompleteGammaInt n (c₀ / c - 1) := by
  rw [perm_rescaledDiag1_eq_mul_C1 n c₀ hc, C1_eq_exp_mul_upperIncompleteGammaInt, mul_assoc]

/-- Remark 1.4 (``, combinatorial sum): over any commutative semiring `R`,
`C'_n = ∑_{j=0}^n D_{n, j} c^{n - j} c₀^j`. -/
theorem perm_rescaledDiag1_eq_sum_rencontres {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c : R) :
    perm (rescaledDiag1 n c₀ c) =
      ∑ j ∈ Finset.range (n + 1), (rencontres n j : R) * c ^ (n - j) * c₀ ^ j := by
  rw [perm_eq_sum_perm_row]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ p : Fin n, rescaledDiag1 n c₀ c p (σ p)) =
        c ^ (n - σ.fixedPointCount) * c₀ ^ σ.fixedPointCount := by
    intro σ
    have hterm : ∀ p : Fin n,
        rescaledDiag1 n c₀ c p (σ p) = if p ∈ σ.fixedPointFinset then c₀ else c := by
      intro p
      by_cases hp : σ p = p
      · have hp' : p ∈ σ.fixedPointFinset := Equiv.Perm.mem_fixedPointFinset_iff.2 hp
        rw [rescaledDiag1_def, ite_eq_left hp.symm, ite_eq_left hp']
      · have hp' : p ∉ σ.fixedPointFinset := by rwa [Equiv.Perm.mem_fixedPointFinset_iff]
        rw [rescaledDiag1_def, ite_eq_right (Ne.symm hp), ite_eq_right hp']
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
    have hmem : (Finset.univ.filter (fun p : Fin n ↦ p ∈ σ.fixedPointFinset)).card =
        σ.fixedPointCount := by
      have heq : Finset.univ.filter (fun p : Fin n ↦ p ∈ σ.fixedPointFinset) =
          σ.fixedPointFinset := by
        ext p
        simp
      rw [heq]
      rfl
    have hnotmem : (Finset.univ.filter (fun p : Fin n ↦ p ∉ σ.fixedPointFinset)).card =
        n - σ.fixedPointCount := by
      have heq : Finset.univ.filter (fun p : Fin n ↦ p ∉ σ.fixedPointFinset) =
          σ.fixedPointFinsetᶜ := by
        ext p
        simp
      rw [heq, Finset.card_compl, Fintype.card_fin]
      rfl
    rw [hmem, hnotmem, mul_comm]
  simp_rw [hprod]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      σ.fixedPointCount ∈ Finset.range (n + 1) := by
    intro σ _
    rw [Finset.mem_range]
    have hle := σ.fixedPointCount_le_card
    rw [Fintype.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = j),
        c ^ (n - σ.fixedPointCount) * c₀ ^ σ.fixedPointCount) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = j),
        c ^ (n - j) * c₀ ^ j := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.1 hσ).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hfilt :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = j) =
        Equiv.Perm.rencontres (Fin n) j := by
    ext σ
    simp [Equiv.Perm.mem_rencontres_iff]
  rw [hfilt, Nat.card_rencontres_fin, rencontres_eq_rencontreNumber]

/-- Remark 1.4 (``, Laplace integral): for all `c₀, c : ℝ`,
`C'_n = ∫_0^∞ (c₀ - c + c t)^n e^{-t} dt`. -/
theorem perm_rescaledDiag1_eq_integral (n : ℕ) (c₀ c : ℝ) :
    perm (rescaledDiag1 n c₀ c) = ∫ t in Ioi (0 : ℝ), (c₀ - c + c * t) ^ n * Real.exp (-t) := by
  by_cases hc : c = 0
  · subst hc
    rw [perm_rescaledDiag1_eq_sum_rencontres, Finset.sum_eq_single n]
    · simp only [sub_zero, zero_mul, add_zero, Nat.sub_self, pow_zero, mul_one,
        rencontres_eq_rencontreNumber, Nat.rencontreNumber_self, Nat.cast_one, one_mul]
      have hconst : (∫ t in Ioi (0 : ℝ), c₀ ^ n * Real.exp (-t)) =
          c₀ ^ n * upperIncompleteGammaInt 0 0 := by
        rw [upperIncompleteGammaInt_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      rw [hconst, upperIncompleteGammaInt_zero, neg_zero, Real.exp_zero, mul_one]
    · intro j hj hjn
      have hlt : j < n := by
        rw [Finset.mem_range] at hj
        omega
      have hne : n - j ≠ 0 := by omega
      simp [zero_pow hne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.2 (Nat.lt_succ_self n)))
  · rw [perm_rescaledDiag1_eq_upperIncompleteGammaInt n c₀ hc, upperIncompleteGammaInt_def,
      ← integral_Ioi_zero_comp_add (fun u : ℝ ↦ u ^ n * Real.exp (-u)) (c₀ / c - 1),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hlin : c * (t + (c₀ / c - 1)) = c₀ - c + c * t := by
      field_simp [hc]
      ring
    calc
      c ^ n * Real.exp (c₀ / c - 1) * ((t + (c₀ / c - 1)) ^ n * Real.exp (-(t + (c₀ / c - 1))))
        = (c * (t + (c₀ / c - 1))) ^ n *
            (Real.exp (c₀ / c - 1) * Real.exp (-(t + (c₀ / c - 1)))) := by
          rw [mul_pow]
          ring
      _ = (c₀ - c + c * t) ^ n * Real.exp (-t) := by
          rw [hlin, ← Real.exp_add]
          congr 2
          ring

/-- Counterexample witness at `n = 1, c₀ = 0, c = 1` for the two typographical swaps in Eq.
(``, line 266): `per C'_1 = 0`, whereas the printed sum evaluates to `1`
and the printed integrand `(c - c₀ + c t)^1 e^{-t}` integrates to `2`. -/
theorem remark_1_4_counterexample_n1 :
    perm (rescaledDiag1 1 (0 : ℝ) 1) = 0 ∧
      (∑ j ∈ Finset.range 2, (rencontres 1 j : ℝ) * (1 : ℝ) ^ j * (0 : ℝ) ^ (1 - j)) = 1 ∧
      (∫ t in Ioi (0 : ℝ), ((1 : ℝ) - 0 + 1 * t) ^ 1 * Real.exp (-t)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [Finset.sum_range_succ, rencontres_eq_rencontreNumber]
  · have hlin :
        (∫ t in Ioi (0 : ℝ), ((1 : ℝ) - 0 + 1 * t) ^ 1 * Real.exp (-t)) =
          upperIncompleteGammaInt 0 0 + upperIncompleteGammaInt 1 0 := by
      rw [upperIncompleteGammaInt_def, upperIncompleteGammaInt_def,
        ← integral_add (integrableOn_pow_mul_exp_neg_Ioi 0 0)
          (integrableOn_pow_mul_exp_neg_Ioi 1 0)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hlin, upperIncompleteGammaInt_succ, upperIncompleteGammaInt_zero]
    norm_num

/-- Remark 1.5 (`k = 0`): the permanent of the `n × n` all-ones matrix `J` is `n!`. -/
theorem perm_allOnesMat (R : Type*) [CommSemiring R] (n : ℕ) :
    perm (allOnesMat R n) = (n.factorial : R) := by
  rw [perm_eq_sum_perm_row]
  simp [Fintype.card_perm]

/-- Remark 1.5 (`c₀ = 1` specialization of ``): `Γ(n + 1, 0) = n!`. -/
theorem upperIncompleteGammaInt_zero_right (n : ℕ) :
    upperIncompleteGammaInt n 0 = (n.factorial : ℝ) := by
  have h := C1_eq_exp_mul_upperIncompleteGammaInt n 1
  rw [C1_def, bandCirc_diag1Tuple_one, perm_allOnesMat] at h
  simpa using h.symm

end Remarks13To15

end Papers.arxiv_2109_01740
