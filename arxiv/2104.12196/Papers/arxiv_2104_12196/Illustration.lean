module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12196.Quartets

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Illustration: An Example of Kolbergization and *Théorème dièse*

This module formalizes *Illustration — Un exemple de kolbergisation* and *Théorème dièse* from
Labib Haddad's `arXiv:2104.12196` (`main.tex`, lines 351–422),
independently of `KolbergTheorem.lean`.

## Main declarations

* `haddadSharpV`, `haddadSharpU`, `hasSum_haddadSharpV_egf`, `associatedToOrigSeq_haddadSharpV`,
  `haddadSharpU_zero`–`haddadSharpU_seven`: EGF reciprocity and formulas for $u_0 \dots u_7$.
* `haddadSharpDomainY`, `haddadSharpTerm`, `haddadSharpH`, `haddadSharpQuartet`, `haddadSharpR`,
  `haddadSharpG_zero`, `haddadSharpF_zero`, `haddadSharpG_eq_exp_mul_ratFunc`,
  `haddadSharpFertileQuartet`: Haddad's fertile quartet $\mathcal{K}^\sharp$.
* `haddad_sharp_linearComb_summable`, `haddad_sharp_linearComb_transcendental`,
  `haddad_diesis_summable`, `haddad_diesis_theorem`, `haddad_diesis_theorem_at_zero`:
  linear-combination transcendence and *Théorème dièse* ($r \notin -\mathbb{N}$ and $r = 0$).
-/

namespace Papers.arxiv_2104_12196
public section
noncomputable section
open Complex Finset
open scoped Topology RatFunc Polynomial Nat

section SequenceIllustration
/-- Original EGF coefficients $v_n(y)$ for $G_0(t, y) = (1 + 2/y + t^2) e^{y t}$. -/
def haddadSharpV (y : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then (y + 2) / y else (y ^ 2 + 2 * y + (n : ℂ) * ((n : ℂ) - 1)) * y ^ ((n : ℤ) - 2)
/-- Definitional unfolding of `haddadSharpV`. -/
theorem haddadSharpV_def (y : ℂ) (n : ℕ) : haddadSharpV y n = if n = 0 then (y + 2) / y
    else (y ^ 2 + 2 * y + (n : ℂ) * ((n : ℂ) - 1)) * y ^ ((n : ℤ) - 2) := by rfl
@[simp] theorem haddadSharpV_zero (y : ℂ) : haddadSharpV y 0 = (y + 2) / y := by
  simp [haddadSharpV_def]
theorem haddadSharpV_one {y : ℂ} (hy : y ≠ 0) : haddadSharpV y 1 = y + 2 := by
  rw [haddadSharpV_def, ite_eq_right one_ne_zero]; simp only [Nat.cast_one, sub_self, mul_zero,
    add_zero, show (1 : ℤ) - 2 = -1 by rfl, zpow_neg, zpow_one]; field_simp [hy]
theorem haddadSharpV_of_two_le {y : ℂ} {n : ℕ} (hn : 2 ≤ n) : haddadSharpV y n =
    (y ^ 2 + 2 * y + (n : ℂ) * ((n : ℂ) - 1)) * y ^ (n - 2) := by
  rw [haddadSharpV_def, ite_eq_right (by omega), show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
    zpow_natCast]

/-- Transformed EGF coefficients $u_n(y) = (y + 2)(y^2 + 2 n y + 2 n^2 - n)(y + n)^{n - 3}$. -/
def haddadSharpU (y : ℂ) (n : ℕ) : ℂ :=
  (y + 2) * (y ^ 2 + 2 * (n : ℂ) * y + 2 * (n : ℂ) ^ 2 - (n : ℂ)) * (y + (n : ℂ)) ^ ((n : ℤ) - 3)
/-- Definitional unfolding of `haddadSharpU`. -/
theorem haddadSharpU_def (y : ℂ) (n : ℕ) : haddadSharpU y n = (y + 2) *
    (y ^ 2 + 2 * (n : ℂ) * y + 2 * (n : ℂ) ^ 2 - (n : ℂ)) * (y + (n : ℂ)) ^ ((n : ℤ) - 3) := by
  rfl
theorem haddadSharpU_of_three_le (y : ℂ) {n : ℕ} (hn : 3 ≤ n) : haddadSharpU y n = (y + 2) *
    (y ^ 2 + 2 * (n : ℂ) * y + 2 * (n : ℂ) ^ 2 - (n : ℂ)) * (y + (n : ℂ)) ^ (n - 3) := by
  rw [haddadSharpU_def, show (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast]

/-- EGF expansion for $G_0(t, y) = (1 + 2/y + t^2) e^{y t}$. -/
theorem hasSum_haddadSharpV_egf {y : ℂ} (hy : y ≠ 0) (t : ℂ) :
    HasSum (fun n : ℕ ↦ haddadSharpV y n * t ^ n / (n.factorial : ℂ))
      ((1 + 2 / y + t ^ 2) * Complex.exp (y * t)) := by
  have hexp : HasSum (fun n : ℕ ↦ (y * t) ^ n / (n.factorial : ℂ)) (Complex.exp (y * t)) :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (y * t)
  let g : ℕ → ℂ := fun n ↦ if n < 2 then 0 else t ^ 2 * ((y * t) ^ (n - 2) / ((n - 2)! : ℂ))
  have h2 : HasSum g (t ^ 2 * Complex.exp (y * t)) := (hasSum_nat_add_iff' 2).mp <| by
    simp only [g, Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte, sub_zero]
    simpa [Nat.not_lt.mpr (Nat.le_add_left 2 _)] using hexp.mul_left (t ^ 2)
  rw [add_mul]; refine ((hexp.mul_left (1 + 2 / y)).add h2).congr_fun fun n ↦ ?_
  rcases n with _ | _ | m
  · simp [g, haddadSharpV_zero]; field_simp [hy]
  · simp [g, haddadSharpV_one hy]; field_simp [hy]
  · simp only [g, show ¬ m + 2 < 2 by omega, ↓reduceIte,
      haddadSharpV_of_two_le (by omega : 2 ≤ m + 2), show m + 1 + 1 - 2 = m by omega]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2)), hy]
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

private lemma haddadSharpV_succ_decomp {y : ℂ} (hy : y ≠ 0) (j : ℕ) :
    haddadSharpV y (j + 1) = (y + 2) * y ^ j +
      ((j * (j - 1) : ℕ) : ℂ) * y ^ (j - 1) + ((2 * j : ℕ) : ℂ) * y ^ (j - 1) := by
  rcases j with _ | j
  · simp [haddadSharpV_one hy]
  · rw [haddadSharpV_of_two_le (by omega), show j + 1 + 1 - 2 = j by omega,
      show j + 1 - 1 = j by omega, pow_succ']; push_cast; ring

/-- Reciprocity identity `associatedToOrigSeq (haddadSharpV y) n = haddadSharpU y n` for
`n ≥ 3`, requiring only `y ≠ 0`. -/
theorem associatedToOrigSeq_haddadSharpV_of_ne {y : ℂ} (hy : y ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    associatedToOrigSeq (haddadSharpV y) n = haddadSharpU y n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [associatedToOrigSeq_of_ne_zero _ (by omega), haddadSharpU_of_three_le y (by omega)]
  rw [show ∑ k ∈ Icc 1 (m + 3), (((m + 3 - 1).choose (k - 1) : ℂ) *
      ((m + 3 : ℕ) : ℂ) ^ (m + 3 - k) * haddadSharpV y k) = ∑ j ∈ range (m + 3),
      ((m + 2).choose j : ℂ) * (m + 3 : ℂ) ^ (m + 2 - j) * haddadSharpV y (j + 1) from
    sum_nbij' (· - 1) (· + 1) (fun _ hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
      (fun _ hj ↦ mem_Icc.mpr ⟨Nat.le_add_left 1 _, by have := mem_range.mp hj; omega⟩)
      (fun _ hk ↦ Nat.sub_add_cancel (mem_Icc.mp hk).1) (fun _ _ ↦ Nat.add_sub_cancel _ 1)
      fun k hk ↦ by have := mem_Icc.mp hk; rw [show m + 3 - 1 = m + 2 by omega,
        show m + 3 - k = m + 2 - (k - 1) by omega, Nat.sub_add_cancel this.1]; push_cast; rfl]
  simp_rw [haddadSharpV_succ_decomp hy]
  have hsplit : ∑ j ∈ range (m + 3), ((m + 2).choose j : ℂ) * (m + 3 : ℂ) ^ (m + 2 - j) *
      ((y + 2) * y ^ j + ((j * (j - 1) : ℕ) : ℂ) * y ^ (j - 1) +
        ((2 * j : ℕ) : ℂ) * y ^ (j - 1)) = (y + 2) * (y + (m + 3 : ℂ)) ^ (m + 2) +
      (∑ j ∈ range (m + 3), ((m + 2).choose j : ℂ) * ((j * (j - 1) : ℕ) : ℂ) *
        (m + 3 : ℂ) ^ (m + 2 - j) * y ^ (j - 1)) + ∑ j ∈ range (m + 3),
      ((m + 2).choose j : ℂ) * ((2 * j : ℕ) : ℂ) * (m + 3 : ℂ) ^ (m + 2 - j) * y ^ (j - 1) := by
    rw [add_pow y (m + 3 : ℂ) (m + 2), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hsum2 : ∑ j ∈ range (m + 3), ((m + 2).choose j : ℂ) * ((j * (j - 1) : ℕ) : ℂ) *
      (m + 3 : ℂ) ^ (m + 2 - j) * y ^ (j - 1) =
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * y * (y + (m + 3 : ℂ)) ^ m := by
    rw [sum_range_succ', sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, zero_mul, Nat.cast_zero, add_zero]
    rw [add_pow y (m + 3 : ℂ) m, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    have ha := Nat.add_one_mul_choose_eq m i; have hb := Nat.add_one_mul_choose_eq (m + 1) (i + 1)
    have h1C : (((m : ℂ) + 2) * ((m : ℂ) + 1)) * (m.choose i : ℂ) =
        (((i + 2) * (i + 1) : ℕ) : ℂ) * ((m + 2).choose (i + 2) : ℂ) := by exact_mod_cast
      (by nlinarith : (m + 2) * (m + 1) * m.choose i = (i + 2) * (i + 1) * (m + 2).choose (i + 2))
    rw [show i + 1 + 1 = i + 2 by omega, show m + 2 - (i + 2) = m - i by omega, pow_succ']
    linear_combination (y ^ i * (m + 3 : ℂ) ^ (m - i) * y) * (-h1C)
  have hsum3 : ∑ j ∈ range (m + 3), ((m + 2).choose j : ℂ) * ((2 * j : ℕ) : ℂ) *
      (m + 3 : ℂ) ^ (m + 2 - j) * y ^ (j - 1) =
      2 * ((m : ℂ) + 2) * (y + (m + 3 : ℂ)) ^ (m + 1) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [add_pow y (m + 3 : ℂ) (m + 1), mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    have ha := Nat.add_one_mul_choose_eq (m + 1) i
    have h1C : ((m : ℂ) + 2) * ((m + 1).choose i : ℂ) =
        ((i + 1 : ℕ) : ℂ) * ((m + 2).choose (i + 1) : ℂ) := by exact_mod_cast
      (by linarith : (m + 2) * (m + 1).choose i = (i + 1) * (m + 2).choose (i + 1))
    rw [show m + 2 - (i + 1) = m + 1 - i by omega]; push_cast at h1C ⊢
    linear_combination (2 * (m + 3 : ℂ) ^ (m + 1 - i) * y ^ i) * (-h1C)
  rw [hsplit, hsum2, hsum3]; push_cast; rw [show (y + ((m : ℂ) + 3)) ^ (m + 2) =
    (y + (m + 3)) ^ 2 * (y + (m + 3)) ^ m by rw [← pow_add]; ring, pow_succ _ m]; ring

/-- Reciprocity identity `associatedToOrigSeq (haddadSharpV y) n = haddadSharpU y n` for all
`n : ℕ` when `y ≠ 0, -1, -2`. -/
theorem associatedToOrigSeq_haddadSharpV {y : ℂ} (hy : ∀ k : ℕ, k < 3 → y ≠ -(k : ℂ))
    (n : ℕ) : associatedToOrigSeq (haddadSharpV y) n = haddadSharpU y n := by
  have hy0 : y ≠ 0 := by simpa using hy 0 (by omega)
  rcases n with _ | _ | _ | m
  · simp [haddadSharpU_def, haddadSharpV_zero, zpow_neg]; field_simp [hy0]
  · rw [associatedToOrigSeq_one, haddadSharpV_one hy0, haddadSharpU_def]
    simp only [Nat.zero_add, Nat.cast_one, mul_one, one_pow, show (1 : ℤ) - 3 = -2 by rfl,
      zpow_neg]
    field_simp [show y + 1 ≠ 0 from fun h ↦ hy 1 (by omega) (by linear_combination h)]; ring
  · rw [associatedToOrigSeq_of_ne_zero _ (by omega), show Icc 1 2 = {1, 2} by decide,
      sum_pair (by decide), haddadSharpV_one hy0, haddadSharpV_of_two_le (by omega),
      haddadSharpU_def, show ((2 : ℕ) : ℤ) - 3 = -1 by rfl, zpow_neg, zpow_one]
    simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self,
      pow_zero, Nat.cast_ofNat]
    field_simp [show y + 2 ≠ 0 from fun h ↦ hy 2 (by omega) (by linear_combination h)]; ring
  · exact associatedToOrigSeq_haddadSharpV_of_ne hy0 (by omega)

@[simp] theorem haddadSharpU_zero {y : ℂ} (hy : y ≠ 0) : haddadSharpU y 0 = (y + 2) / y := by
  rw [haddadSharpU_def]; simp; field_simp [hy]
@[simp] theorem haddadSharpU_one {y : ℂ} (hy : y ≠ -1) : haddadSharpU y 1 = y + 2 := by
  rw [haddadSharpU_def]; simp only [Nat.cast_one, mul_one, one_pow,
    show (1 : ℤ) - 3 = -2 by rfl, zpow_neg]
  norm_cast; field_simp [show y + 1 ≠ 0 from fun h ↦ hy (by linear_combination h)]; ring
@[simp] theorem haddadSharpU_two {y : ℂ} (hy : y ≠ -2) :
    haddadSharpU y 2 = y ^ 2 + 4 * y + 6 := by
  rw [haddadSharpU_def]; simp only [show ((2 : ℕ) : ℤ) - 3 = -1 by rfl, zpow_neg, zpow_one]
  push_cast; field_simp [show y + 2 ≠ 0 from fun h ↦ hy (by linear_combination h)]; ring
@[simp] theorem haddadSharpU_three (y : ℂ) : haddadSharpU y 3 = (y + 2) * (y ^ 2 + 6 * y + 15) :=
  by rw [haddadSharpU_of_three_le y (by omega)]; push_cast; ring
@[simp] theorem haddadSharpU_four (y : ℂ) : haddadSharpU y 4 = (y + 2) * (y ^ 2 + 8 * y + 28) *
    (y + 4) := by rw [haddadSharpU_of_three_le y (by omega)]; push_cast; ring
@[simp] theorem haddadSharpU_five (y : ℂ) : haddadSharpU y 5 = (y + 2) * (y ^ 2 + 10 * y + 45) *
    (y + 5) ^ 2 := by rw [haddadSharpU_of_three_le y (by omega)]; push_cast; ring
@[simp] theorem haddadSharpU_six (y : ℂ) : haddadSharpU y 6 = (y + 2) * (y ^ 2 + 12 * y + 66) *
    (y + 6) ^ 3 := by rw [haddadSharpU_of_three_le y (by omega)]; push_cast; ring
@[simp] theorem haddadSharpU_seven (y : ℂ) : haddadSharpU y 7 = (y + 2) * (y ^ 2 + 14 * y + 91) *
    (y + 7) ^ 4 := by rw [haddadSharpU_of_three_le y (by omega)]; push_cast; ring
end SequenceIllustration

section HaddadSharpQuartet
/-- Parameter domain $Y_k^\sharp = \{y \in \mathbb{C} \mid \forall n \in \mathbb{N},\ n < k + 3
\to y \neq -n\}$ for Haddad's quartet $\mathcal{K}^\sharp$. -/
def haddadSharpDomainY (k : ℤ) : Set ℂ := {y : ℂ | ∀ n : ℕ, (n : ℤ) < k + 3 → y ≠ -(n : ℂ)}
/-- Definitional unfolding of `haddadSharpDomainY`. -/
theorem haddadSharpDomainY_def (k : ℤ) :
    haddadSharpDomainY k = {y : ℂ | ∀ n : ℕ, (n : ℤ) < k + 3 → y ≠ -(n : ℂ)} := by rfl
/-- Membership characterization for `haddadSharpDomainY`. -/
@[simp, grind =] theorem mem_haddadSharpDomainY_iff {k : ℤ} {y : ℂ} :
    y ∈ haddadSharpDomainY k ↔ ∀ n : ℕ, (n : ℤ) < k + 3 → y ≠ -(n : ℂ) := Iff.rfl
/-- Each complement `(haddadSharpDomainY k)ᶜ` is finite. -/
theorem haddadSharpDomainY_cofinite (k : ℤ) : (haddadSharpDomainY k)ᶜ.Finite := by
  refine ((Finset.range (k + 3).toNat).image fun n : ℕ ↦ -(n : ℂ)).finite_toSet.subset ?_
  intro y hy; simp only [Set.mem_compl_iff, mem_haddadSharpDomainY_iff, not_forall, not_not] at hy
  obtain ⟨n, _, hyn⟩ := hy
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), hyn.symm⟩)

/-- The $n$-th series term of $H_k^\sharp(x, y)$. -/
def haddadSharpTerm (k : ℤ) (n : ℕ) (x y : ℂ) : ℂ :=
  (y + 2) * (y ^ 2 + 2 * (n : ℂ) * y + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
    (y + (n : ℂ)) ^ ((n : ℤ) - k - 3) * x ^ n / (n.factorial : ℂ)
/-- Definitional unfolding of `haddadSharpTerm`. -/
theorem haddadSharpTerm_def (k : ℤ) (n : ℕ) (x y : ℂ) : haddadSharpTerm k n x y =
    (y + 2) * (y ^ 2 + 2 * (n : ℂ) * y + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
      (y + (n : ℂ)) ^ ((n : ℤ) - k - 3) * x ^ n / (n.factorial : ℂ) := by rfl
/-- The analytic family $H_k^\sharp(x, y) = \sum_{n=0}^{\infty} haddadSharpTerm(k, n, x, y)$. -/
def haddadSharpH (k : ℤ) (x y : ℂ) : ℂ := ∑' n : ℕ, haddadSharpTerm k n x y
/-- Definitional unfolding of `haddadSharpH`. -/
theorem haddadSharpH_def (k : ℤ) (x y : ℂ) :
    haddadSharpH k x y = ∑' n : ℕ, haddadSharpTerm k n x y := by rfl
private lemma haddadSharpTerm_zero_k_eq {n : ℕ} {x y : ℂ} :
    haddadSharpTerm 0 n x y = haddadSharpU y n * x ^ n / (n.factorial : ℂ) := by
  simp [haddadSharpTerm_def, haddadSharpU_def]
private lemma summable_of_le_treeSeries {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (N : ℕ) {r' C : ℝ} (hr'0 : 0 ≤ r') (hr' : r' < Real.exp (-1))
    (hbd : ∀ m : ℕ, ‖f (m + N)‖ ≤ C * Real.treeSeriesTerm (m + N) r') : Summable f :=
  Summable.of_norm ((summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    hbd (((Real.summable_treeSeriesTerm (by rwa [abs_of_nonneg hr'0])).comp_injective
      (add_left_injective N)).mul_left C)))
private lemma exists_nat_pow_mul_rpow_le (M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ M * ρ ^ n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one M (by rwa [abs_of_nonneg hρ0])) 1 zero_lt_one
  refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ (n : ℝ) ^ M * ρ ^ n), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) ^ M * ρ ^ k)
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · have h1 := hN n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le.trans (le_max_left _ _)
private lemma norm_quad_le {w : ℂ} {Y : ℝ} (hw : ‖w‖ ≤ Y) {n : ℕ} (hn : 1 ≤ n) :
    ‖w ^ 2 + 2 * (n : ℂ) * w + 2 * (n : ℂ) ^ 2 - (n : ℂ)‖ ≤
      (Y ^ 2 + 2 * Y + 3) * (n : ℝ) ^ 2 := by
  have h1 := norm_sub_le (w ^ 2 + 2 * (n : ℂ) * w + 2 * (n : ℂ) ^ 2) (n : ℂ)
  have h2 := norm_add_le (w ^ 2 + 2 * (n : ℂ) * w) (2 * (n : ℂ) ^ 2)
  have h3 := norm_add_le (w ^ 2) (2 * (n : ℂ) * w)
  simp only [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by decide)
  linarith [(mul_le_mul hsq hw (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _),
    (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans
      (le_mul_of_one_le_right (sq_nonneg Y) (one_le_pow₀ hn1 (n := 2)))]
private lemma treeSeries_shift_bound (s : ℤ) (d : ℕ) {Y r r' : ℝ} (hY0 : 0 ≤ Y)
    (hr0 : 0 ≤ r) (hr : r < r') :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, s.natAbs + 1 ≤ n → ∀ w : ℂ, ‖w‖ ≤ Y →
      (n : ℝ) ^ d * ‖w + (n : ℂ)‖ ^ ((n : ℤ) - s) * r ^ n / (n.factorial : ℝ) ≤
        C * Real.treeSeriesTerm n r' := by
  have hr'_pos : 0 < r' := lt_of_le_of_lt hr0 hr; let M : ℕ := s.natAbs + 1
  obtain ⟨C₀, _, hC₀⟩ :=
    exists_nat_pow_mul_rpow_le (d + M) (div_nonneg hr0 hr'_pos.le) ((div_lt_one hr'_pos).mpr hr)
  refine ⟨C₀ * Real.exp (M * Y), by positivity, fun n hn w hw ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let m : ℕ := ((n : ℤ) - s).toNat; have hm_le : m ≤ n + s.natAbs := by omega
  have hwn_le : ‖w + (n : ℂ)‖ ≤ (n : ℝ) * Real.exp (Y / n) := by
    have htr : ‖w + (n : ℂ)‖ ≤ ‖w‖ + (n : ℝ) := by
      simpa [Complex.norm_natCast] using norm_add_le w (n : ℂ)
    exact (htr.trans_eq (show ‖w‖ + (n : ℝ) = (n : ℝ) * (1 + ‖w‖ / n) by
        field_simp [hnpos.ne']; ring)).trans (mul_le_mul_of_nonneg_left (by
      linarith [div_le_div_of_nonneg_right hw hnpos.le, Real.add_one_le_exp (Y / n)]) hnpos.le)
  have hzpow_le :
      ‖w + (n : ℂ)‖ ^ ((n : ℤ) - s) ≤ (n : ℝ) ^ (n - 1) * (n : ℝ) ^ M * Real.exp (M * Y) := by
    rw [← show ((m : ℕ) : ℤ) = (n : ℤ) - s from Int.toNat_of_nonneg (by omega), zpow_natCast]
    have hpow1 := pow_le_pow_left₀ (norm_nonneg _) hwn_le m
    rw [mul_pow, ← Real.exp_nat_mul] at hpow1
    have hpow_n : (n : ℝ) ^ m ≤ (n : ℝ) ^ (n - 1) * (n : ℝ) ^ M := by
      simpa [← pow_add, show (n - 1) + M = n + s.natAbs by omega] using
        pow_le_pow_right₀ (by exact_mod_cast hn1) hm_le
    have hexp_m : Real.exp ((m : ℝ) * (Y / n)) ≤ Real.exp (M * Y) := Real.exp_le_exp.mpr <| by
      have hm_nat : m ≤ M * n := hm_le.trans <| by
        simpa [M, add_mul, one_mul, add_comm n] using
          Nat.add_le_add_right (Nat.le_mul_of_pos_right s.natAbs hn1) n
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_nat : (m : ℝ) ≤ (M : ℝ) * n)
        (div_nonneg hY0 hnpos.le)).trans_eq (by field_simp [hnpos.ne'])
    exact hpow1.trans (mul_le_mul hpow_n hexp_m (Real.exp_pos _).le (by positivity))
  rw [Real.treeSeriesTerm_of_ne_zero (by omega),
    show C₀ * Real.exp (M * Y) * ((n : ℝ) ^ (n - 1) / (n.factorial : ℝ) * r' ^ n) =
      (C₀ * Real.exp (M * Y) * ((n : ℝ) ^ (n - 1) * r' ^ n)) / (n.factorial : ℝ) by ring]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n.factorial)
  have hrr : r ^ n = (r / r') ^ n * r' ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr'_pos.ne')]
  calc (n : ℝ) ^ d * ‖w + (n : ℂ)‖ ^ ((n : ℤ) - s) * r ^ n
      ≤ (n : ℝ) ^ d * ((n : ℝ) ^ (n - 1) * (n : ℝ) ^ M * Real.exp (M * Y)) * r ^ n := by gcongr
    _ = ((n : ℝ) ^ (d + M) * (r / r') ^ n) * Real.exp (M * Y) * ((n : ℝ) ^ (n - 1) * r' ^ n) :=
        by rw [hrr, pow_add]; ring
    _ ≤ C₀ * Real.exp (M * Y) * ((n : ℝ) ^ (n - 1) * r' ^ n) := by have := hC₀ n; gcongr
private lemma haddadSharpTerm_pow_bound (k : ℤ) (d : ℕ) (y : ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.exp (-1)) : ∃ C : ℝ, 0 < C ∧ ∃ r' : ℝ, r < r' ∧ r' < Real.exp (-1) ∧
      ∀ n : ℕ, k.natAbs + 4 ≤ n → ∀ x w : ℂ, ‖x‖ ≤ r → ‖w - y‖ ≤ 1 →
        (n : ℝ) ^ d * ‖haddadSharpTerm k n x w‖ ≤ C * Real.treeSeriesTerm n r' := by
  let r' : ℝ := (r + Real.exp (-1)) / 2; have hr_lt : r < r' := by dsimp [r']; linarith
  have hr'_lt : r' < Real.exp (-1) := by dsimp [r']; linarith
  let Y : ℝ := ‖y‖ + 1
  obtain ⟨C₀, _, hbd⟩ := treeSeries_shift_bound (k + 3) (d + 2) (Y := Y) (by positivity) hr0 hr_lt
  refine ⟨(Y + 2) * (Y ^ 2 + 2 * Y + 3) * C₀, by positivity, r', hr_lt, hr'_lt,
    fun n hn x w hx hw ↦ ?_⟩
  have hw_le : ‖w‖ ≤ Y := by
    linarith [show ‖w‖ ≤ ‖w - y‖ + ‖y‖ by simpa using norm_add_le (w - y) y]
  have hpoly1 : ‖w + 2‖ ≤ Y + 2 := (norm_add_le w 2).trans (by rw [Complex.norm_ofNat]; linarith)
  have hpoly2 := norm_quad_le hw_le (by omega : 1 ≤ n); have hbd' := hbd n (by omega) w hw_le
  rw [haddadSharpTerm_def, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    norm_zpow, show (n : ℤ) - k - 3 = (n : ℤ) - (k + 3) by omega]
  calc (n : ℝ) ^ d * (‖w + 2‖ * ‖w ^ 2 + 2 * (n : ℂ) * w + 2 * (n : ℂ) ^ 2 - (n : ℂ)‖ *
        ‖w + (n : ℂ)‖ ^ ((n : ℤ) - (k + 3)) * ‖x‖ ^ n / (n.factorial : ℝ))
      ≤ (n : ℝ) ^ d * ((Y + 2) * ((Y ^ 2 + 2 * Y + 3) * (n : ℝ) ^ 2) *
          ‖w + (n : ℂ)‖ ^ ((n : ℤ) - (k + 3)) * r ^ n / (n.factorial : ℝ)) := by gcongr
    _ = (Y + 2) * (Y ^ 2 + 2 * Y + 3) * ((n : ℝ) ^ (d + 2) * ‖w + (n : ℂ)‖ ^
          ((n : ℤ) - (k + 3)) * r ^ n / (n.factorial : ℝ)) := by rw [pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by ring)

/-- Absolute summability of `haddadSharpTerm k n x y` on `Metric.ball 0 (Real.exp (-1))`. -/
theorem summable_haddadSharpTerm (k : ℤ) (y : ℂ) {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦ haddadSharpTerm k n x y := by
  obtain ⟨C, _, r', hr', hr'_lt, hbd⟩ := haddadSharpTerm_pow_bound k 0 y (norm_nonneg x) hx
  exact summable_of_le_treeSeries (C := C) (r' := r') (k.natAbs + 4)
    ((norm_nonneg x).trans hr'.le) hr'_lt fun m ↦ by
      simpa using hbd _ (Nat.le_add_left _ m) x y le_rfl (by simp)

/-- Analyticity of $x \mapsto H_k^\sharp(x, y)$ on `Metric.ball 0 (Real.exp (-1))`. -/
theorem analyticOnNhd_haddadSharpH (k : ℤ) (y : ℂ) :
    AnalyticOnNhd ℂ (fun x ↦ haddadSharpH k x y) (Metric.ball 0 (Real.exp (-1))) := by
  let c : ℕ → ℂ := fun n ↦ haddadSharpTerm k n 1 y
  rw [show (fun x ↦ haddadSharpH k x y) = fun z ↦ ∑' n : ℕ, c n * z ^ n from funext fun x ↦ by
    rw [haddadSharpH_def]; exact tsum_congr fun n ↦ by simp [c, haddadSharpTerm_def]; ring]
  refine analyticOnNhd_tsum_of_summable_norm (Real.exp_pos (-1)) fun r hr0 _ ↦
    (summable_haddadSharpTerm k y (x := (r : ℂ))
      (by simpa [Real.norm_of_nonneg hr0])).norm.congr fun n ↦ ?_
  simp only [c, haddadSharpTerm_def, norm_mul, norm_div, one_pow, mul_one, Complex.norm_real,
    norm_pow, Real.norm_of_nonneg hr0, Complex.norm_natCast]; ring
private lemma summable_haddadSharpTerm_deriv_bound (k : ℤ) (y : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hr : r < Real.exp (-1)) :
    Summable fun n : ℕ ↦ ‖haddadSharpTerm k n 1 y‖ * (n : ℝ) * r ^ (n - 1) := by
  obtain ⟨C, _, r', hr_lt, hr'_lt, hbd⟩ := haddadSharpTerm_pow_bound k 1 y hr0.le hr
  refine summable_of_le_treeSeries (C := C / r) (r' := r') (k.natAbs + 4)
    (hr0.le.trans hr_lt.le) hr'_lt fun m ↦ ?_; set n := m + (k.natAbs + 4)
  rw [Real.norm_of_nonneg (by positivity), show ‖haddadSharpTerm k n 1 y‖ * (n : ℝ) *
      r ^ (n - 1) = ((n : ℝ) ^ 1 * ‖haddadSharpTerm k n (r : ℂ) y‖) / r by
    simp only [haddadSharpTerm_def, one_pow, mul_one, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_one]
    rw [show r ^ (n - 1) = r ^ n / r by
      rw [eq_div_iff hr0.ne', mul_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    ring, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hbd n (Nat.le_add_left _ m) (r : ℂ) y
    (by simp [Real.norm_of_nonneg hr0.le]) (by simp)) hr0.le
private lemma hasDerivAt_haddadSharpH {k : ℤ} {y x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    HasDerivAt (fun z ↦ haddadSharpH k z y)
      (∑' n : ℕ, haddadSharpTerm k n 1 y * (n : ℂ) * x ^ (n - 1)) x := by
  let r : ℝ := (‖x‖ + Real.exp (-1)) / 2; have hr_gt : ‖x‖ < r := by dsimp [r]; linarith
  have hr_lt : r < Real.exp (-1) := by dsimp [r]; linarith
  let c : ℕ → ℂ := fun n ↦ haddadSharpTerm k n 1 y; let g : ℕ → ℂ → ℂ := fun n z ↦ c n * z ^ n
  let g' : ℕ → ℂ → ℂ := fun n z ↦ c n * (n : ℂ) * z ^ (n - 1)
  have hhas := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (summable_haddadSharpTerm_deriv_bound k y (lt_of_le_of_lt (norm_nonneg x) hr_gt) hr_lt)
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n z _ ↦ by rcases n with _ | n <;>
      [simpa [g, g'] using hasDerivAt_const z (c 0);
        simpa [g, g', mul_assoc] using (hasDerivAt_pow (n + 1) z).const_mul (c (n + 1))])
    (fun n z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rcases n with _ | n <;> [simp [g']; (simp only [g', norm_mul, norm_pow,
        Complex.norm_natCast, Nat.add_sub_cancel]; gcongr)])
    (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg x) hr_gt))
    ((summable_haddadSharpTerm k y (x := 0) (by simpa using Real.exp_pos (-1))).congr fun n ↦ by
      simp [g, c, haddadSharpTerm_def]; ring)
    (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hr_gt))
  rwa [show (fun z ↦ ∑' n, g n z) = fun z ↦ haddadSharpH k z y from funext fun z ↦ by
    rw [haddadSharpH_def]
    exact tsum_congr fun n ↦ by simp [g, c, haddadSharpTerm_def]; ring] at hhas
private lemma haddadSharpTerm_rel3 {k : ℤ} {y : ℂ}
    (hy : y ∈ haddadSharpDomainY k ∩ haddadSharpDomainY (k + 1)) (n : ℕ) (x : ℂ) :
    x * (haddadSharpTerm (k + 1) n 1 y * (n : ℂ) * x ^ (n - 1)) +
      y * haddadSharpTerm (k + 1) n x y = haddadSharpTerm k n x y := by
  have hxp : (n : ℂ) * x * x ^ (n - 1) = (n : ℂ) * x ^ n := by
    rcases n with _ | n <;> [simp; rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ']]
  have hcomb : (y + (n : ℂ)) * (y + (n : ℂ)) ^ ((n : ℤ) - (k + 1) - 3) =
      (y + (n : ℂ)) ^ ((n : ℤ) - k - 3) := by
    by_cases hyn : y + (n : ℂ) = 0
    · have : ¬ ((n : ℤ) < (k + 1) + 3) := fun hlt ↦ hy.2 n hlt (by linear_combination hyn)
      rw [hyn, zero_mul, zero_zpow _ (by omega)]
    · rw [← zpow_one_add₀ hyn]; congr 1; omega
  simp only [haddadSharpTerm_def, one_pow, mul_one]
  linear_combination (y + 2) * (y ^ 2 + 2 * (n : ℂ) * y + 2 * (n : ℂ) ^ 2 - (n : ℂ)) /
    (n.factorial : ℂ) * ((y + (n : ℂ)) ^ ((n : ℤ) - (k + 1) - 3) * hxp + x ^ n * hcomb)

/-- Haddad's quartet $\mathcal{K}^\sharp = (F^\sharp, G^\sharp, H^\sharp, K^\sharp)$,
with no `Complex.slitPlane` restriction on `x`. -/
def haddadSharpQuartet : Quartet :=
  Quartet.ofH haddadSharpH haddadSharpDomainY (fun k y _ ↦ analyticOnNhd_haddadSharpH k y)
    fun k y hy x hx ↦ by
      have hxn : ‖x‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [(hasDerivAt_haddadSharpH (k := k + 1) (y := y) hxn).deriv, haddadSharpH_def,
        haddadSharpH_def]
      let r : ℝ := (‖x‖ + Real.exp (-1)) / 2; have hr_gt : ‖x‖ < r := by dsimp [r]; linarith
      have hr_lt : r < Real.exp (-1) := by dsimp [r]; linarith
      have hsum1 : Summable fun n : ℕ ↦ haddadSharpTerm (k + 1) n 1 y * (n : ℂ) * x ^ (n - 1) :=
        Summable.of_norm_bounded (summable_haddadSharpTerm_deriv_bound (k + 1) y
          (lt_of_le_of_lt (norm_nonneg x) hr_gt) hr_lt)
          fun n ↦ by rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]; gcongr
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hsum1.mul_left x).tsum_add ((summable_haddadSharpTerm (k + 1) y hxn).mul_left y)]
      exact tsum_congr fun n ↦ haddadSharpTerm_rel3 hy n x
@[simp] theorem haddadSharpQuartet_F (k : ℤ) (t y : ℂ) :
    haddadSharpQuartet.F k t y = (t * Complex.exp (-t)) ^ y *
      haddadSharpH k (t * Complex.exp (-t)) y := by simp [haddadSharpQuartet]
@[simp] theorem haddadSharpQuartet_G (k : ℤ) (t y : ℂ) :
    haddadSharpQuartet.G k t y = haddadSharpH k (t * Complex.exp (-t)) y := by
  simp [haddadSharpQuartet]
@[simp] theorem haddadSharpQuartet_H (k : ℤ) (x y : ℂ) :
    haddadSharpQuartet.H k x y = haddadSharpH k x y := by simp [haddadSharpQuartet]
@[simp] theorem haddadSharpQuartet_K (k : ℤ) (x y : ℂ) :
    haddadSharpQuartet.K k x y = x ^ y * haddadSharpH k x y := by simp [haddadSharpQuartet]
@[simp] theorem haddadSharpQuartet_domainY (k : ℤ) :
    haddadSharpQuartet.domainY k = haddadSharpDomainY k := by simp [haddadSharpQuartet]

private def haddadPolyPosStep (Q : AlgC⟮X⟯[X]) : AlgC⟮X⟯[X] :=
  let R : AlgC⟮X⟯[X] := (1 - Polynomial.X) * Q
  ∑ j ∈ R.support, Polynomial.C (R.coeff j * (RatFunc.X + (j : AlgC⟮X⟯))⁻¹) * Polynomial.X ^ j
private lemma haddadPolyPosStep_ode (Q : AlgC⟮X⟯[X]) :
    Polynomial.C RatFunc.X * haddadPolyPosStep Q +
      Polynomial.X * (haddadPolyPosStep Q).derivative = (1 - Polynomial.X) * Q := by
  ext j; have hL : (Polynomial.C RatFunc.X * haddadPolyPosStep Q + Polynomial.X *
      (haddadPolyPosStep Q).derivative).coeff j =
      (RatFunc.X + (j : AlgC⟮X⟯)) * (haddadPolyPosStep Q).coeff j := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases j <;> simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; ring
  rw [hL, haddadPolyPosStep, coeff_sum_C_mul_X_pow]; split_ifs with hj
  · rw [mul_left_comm, mul_inv_cancel₀ (by
      rw [← map_natCast RatFunc.C j, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (j : AlgC))), mul_one]
  · rw [mul_zero, Polynomial.notMem_support_iff.mp hj]
private def haddadPolyPos : ℕ → AlgC⟮X⟯[X]
  | 0 => Polynomial.C ((RatFunc.X + 2) / RatFunc.X) + Polynomial.X ^ 2
  | m + 1 => haddadPolyPosStep (haddadPolyPos m)
private lemma haddadPolyPos_ne_zero (m : ℕ) : haddadPolyPos m ≠ 0 := by
  have h0 : (haddadPolyPos m).coeff 0 ≠ 0 := by induction m with
    | zero =>
      simp only [haddadPolyPos, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_pow, ite_eq_right (by decide : (0 : ℕ) ≠ 2), add_zero]
      refine div_ne_zero ?_ (RatFunc.X_ne_zero (K := AlgC))
      rw [← RatFunc.algebraMap_X, ← map_ofNat (algebraMap AlgC[X] AlgC⟮X⟯) 2, ← map_add]
      exact RatFunc.algebraMap_ne_zero
        (by rw [← map_ofNat (Polynomial.C (R := AlgC)) 2]; exact Polynomial.X_add_C_ne_zero 2)
    | succ m ih =>
      have hR0 : ((1 - Polynomial.X) * haddadPolyPos m).coeff 0 = (haddadPolyPos m).coeff 0 := by
        simp [sub_mul]
      rw [haddadPolyPos, haddadPolyPosStep, coeff_sum_C_mul_X_pow]; split_ifs with hmem
      · simpa [hR0] using mul_ne_zero ih (inv_ne_zero RatFunc.X_ne_zero)
      · exact absurd (hR0 ▸ Polynomial.notMem_support_iff.mp hmem) ih
  exact fun hm ↦ h0 (by rw [hm, Polynomial.coeff_zero])
private lemma ratFunc_X_add_nat_inv_mem_avoid (y : ℂ) (j : ℕ) (hy : y ≠ -(j : ℂ)) :
    (RatFunc.X + (j : AlgC⟮X⟯))⁻¹ ∈ ratFuncAvoidSubring y := by
  rw [mem_ratFuncAvoidSubring_iff]
  have hdiv : (RatFunc.X + (j : AlgC⟮X⟯))⁻¹ = algebraMap AlgC[X] AlgC⟮X⟯ 1 /
      algebraMap AlgC[X] AlgC⟮X⟯ (Polynomial.X + Polynomial.C (j : AlgC)) := by
    simp [RatFunc.algebraMap_X]
  exact aeval_ne_zero_of_dvd (denom_dvd_of_div (Polynomial.X_add_C_ne_zero (j : AlgC)) hdiv)
    (by simpa using fun h ↦ hy (by linear_combination h))
private lemma haddadPolyPos_coeff_prop (m : ℕ) :
    (∀ j, m + 3 ≤ j → (haddadPolyPos m).coeff j = 0) ∧ ∀ y ∈ haddadSharpDomainY (m : ℤ),
      ∀ j, (haddadPolyPos m).coeff j ∈ ratFuncAvoidSubring y := by
  induction m with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun y hy j ↦ ?_⟩
    · simp only [haddadPolyPos, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
      split_ifs <;> simp_all
    · have hc : (RatFunc.X + 2) / (RatFunc.X : AlgC⟮X⟯) ∈ ratFuncAvoidSubring y := by
        rw [mem_ratFuncAvoidSubring_iff]; exact aeval_ne_zero_of_dvd (denom_dvd_of_div
          Polynomial.X_ne_zero (by simp [RatFunc.algebraMap_X, map_ofNat] :
            (RatFunc.X + 2) / (RatFunc.X : AlgC⟮X⟯) = algebraMap AlgC[X] AlgC⟮X⟯
              (Polynomial.X + 2) / algebraMap AlgC[X] AlgC⟮X⟯ Polynomial.X))
          (by simpa using hy 0 (by omega))
      rcases j with _ | _ | _ | j <;> simp [haddadPolyPos, hc, zero_mem, one_mem]
  | succ m ih =>
    let Q := haddadPolyPos m; let R := (1 - Polynomial.X) * Q
    have hRcoeff (j : ℕ) : R.coeff j = Q.coeff j - if j = 0 then 0 else Q.coeff (j - 1) := by
      rw [show R = Q - Polynomial.X * Q by dsimp [R]; ring, Polynomial.coeff_sub]
      rcases j with _ | j <;> simp
    have hR0 : ∀ j, m + 4 ≤ j → R.coeff j = 0 := fun j hj ↦ by
      rw [hRcoeff, ih.1 j (by omega)]
      split_ifs <;> [simp; rw [ih.1 (j - 1) (by omega), sub_zero]]
    refine ⟨fun j hj ↦ ?_, fun y hy j ↦ ?_⟩
    · rw [haddadPolyPos, haddadPolyPosStep, coeff_sum_C_mul_X_pow]
      split_ifs with hmem <;> [exact absurd (hR0 j hj) (Polynomial.mem_support_iff.mp hmem); rfl]
    · have hy_m : y ∈ haddadSharpDomainY (m : ℤ) := fun n hn ↦ hy n (by omega)
      rw [haddadPolyPos, haddadPolyPosStep, coeff_sum_C_mul_X_pow]; split_ifs with hmem
      · have hjlt : j < m + 4 :=
          by_contra fun _ ↦ Polynomial.mem_support_iff.mp hmem (hR0 j (by omega))
        refine mul_mem ?_ (ratFunc_X_add_nat_inv_mem_avoid y j (hy j (by omega)))
        rw [hRcoeff]; split_ifs <;> [exact sub_mem (ih.2 y hy_m j) (zero_mem _);
          exact sub_mem (ih.2 y hy_m j) (ih.2 y hy_m (j - 1))]
      · exact zero_mem _
private lemma one_sub_ratFunc_X_ne_zero {K : Type*} [Field K] : (1 - RatFunc.X : K⟮X⟯) ≠ 0 := by
  intro h0; rw [← map_one (algebraMap K[X] K⟮X⟯), ← RatFunc.algebraMap_X, ← map_sub] at h0
  simpa using congrArg (Polynomial.eval 0)
    (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))
private def haddadNeg : ℕ → AlgC⟮X⟯⟮X⟯
  | 0 => algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯
      (Polynomial.C (RatFunc.X + 2) * (1 + Polynomial.X ^ 2)) / (1 - RatFunc.X)
  | n + 1 => (RatFunc.C (RatFunc.X : AlgC⟮X⟯) * haddadNeg n +
      RatFunc.X * RatFunc.deriv (haddadNeg n)) / (1 - RatFunc.X)
private lemma haddadNeg_prop (n : ℕ) :
    ∃ d : ℕ, ∃ P : AlgC[X][X], P.eval 0 ≠ 0 ∧
      haddadNeg n = algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (P.map (algebraMap AlgC[X] AlgC⟮X⟯)) /
        algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ ((Polynomial.X - 1) ^ d) := by
  let sub := algebraMap AlgC[X] AlgC⟮X⟯; let aM := algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯
  have hX1_ne : (RatFunc.X - 1 : AlgC⟮X⟯⟮X⟯) ≠ 0 :=
    fun h ↦ one_sub_ratFunc_X_ne_zero (by linear_combination -h)
  induction n with
  | zero =>
    let P0 : AlgC[X][X] :=
      -(Polynomial.C (Polynomial.X + Polynomial.C 2) * (1 + Polynomial.X ^ 2))
    refine ⟨1, P0, fun h ↦ (Polynomial.X_add_C_ne_zero (2 : AlgC))
        (by simp [P0] at h; linear_combination -h), ?_⟩
    rw [haddadNeg, pow_one, show aM (Polynomial.X - 1) = RatFunc.X - 1 by
        simp [aM, RatFunc.algebraMap_X], div_eq_div_iff one_sub_ratFunc_X_ne_zero hX1_ne]
    simp only [P0, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, map_neg,
      map_add, map_mul, map_one, map_pow, map_ofNat, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    ring
  | succ n ih =>
    obtain ⟨d, P, hP0, hR⟩ := ih; let Q : AlgC[X][X] := (Polynomial.X - 1) ^ d
    let P' : AlgC[X][X] :=
      -(Polynomial.C Polynomial.X * P * Q + Polynomial.X * (Q * P.derivative - P * Q.derivative))
    have hQ_map : Q.map sub = (Polynomial.X - 1 : AlgC⟮X⟯[X]) ^ d := by simp [Q]
    have hQ_ne : Q.map sub ≠ 0 := hQ_map ▸ ((Polynomial.monic_X_sub_C _).pow d).ne_zero
    refine ⟨2 * d + 1, P', by simpa [P', Q] using mul_ne_zero (mul_ne_zero
      Polynomial.X_ne_zero hP0) (pow_ne_zero d (by simp : (0 - 1 : AlgC[X]) ≠ 0)), ?_⟩
    rw [haddadNeg, hR, ← hQ_map, RatFunc.deriv_div (P.map sub) (Q.map sub),
      map_pow aM (Q.map sub) 2, show (1 - RatFunc.X : AlgC⟮X⟯⟮X⟯) = -(RatFunc.X - 1) by ring,
      show aM ((Polynomial.X - 1) ^ (2 * d + 1)) = aM (Q.map sub) ^ 2 * (RatFunc.X - 1) by
        simp only [aM, hQ_map, map_pow, map_sub, map_one, RatFunc.algebraMap_X]; ring]
    simp only [P', Polynomial.map_neg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, Polynomial.derivative_map, map_neg, map_add, map_mul,
      map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have haQ : aM (Q.map sub) ≠ 0 := RatFunc.algebraMap_ne_zero hQ_ne
    dsimp only [aM, sub] at haQ ⊢; field_simp [hX1_ne, haQ]
private lemma monic_eq_X_sub_one_pow {K : Type*} [Field K] :
    ∀ (d : ℕ) {D : K[X]}, D.Monic → D ∣ (Polynomial.X - 1) ^ d →
      ∃ m ≤ d, D = (Polynomial.X - 1) ^ m
  | 0, D, hD, hdvd => ⟨0, le_rfl, (by
      simpa using Polynomial.eq_one_of_monic_natDegree_zero hD
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (by simpa using hdvd))))⟩
  | d + 1, D, hD, hdvd => by
    by_cases hD1 : D = 1
    · exact ⟨0, Nat.zero_le _, by simpa using hD1⟩
    · have hnd : D.natDegree ≠ 0 := fun h0 ↦ hD1 (Polynomial.eq_one_of_monic_natDegree_zero hD h0)
      obtain ⟨D₁, rfl⟩ := (by_contra fun hndvd ↦ hnd <| Polynomial.natDegree_eq_zero_of_isUnit
        (((Polynomial.irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd.mpr
          (by simpa using hndvd)).symm.pow_right.isUnit_of_dvd' dvd_rfl hdvd) :
        (Polynomial.X - 1 : K[X]) ∣ D)
      have hX1 : (Polynomial.X - 1 : K[X]).Monic := by
        rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C 1
      obtain ⟨m, hm_le, hm_eq⟩ := monic_eq_X_sub_one_pow d (hX1.of_mul_monic_left hD)
        (by obtain ⟨q, hq⟩ := hdvd; exact ⟨q, mul_left_cancel₀ hX1.ne_zero
          (by rw [← pow_succ', hq, mul_assoc])⟩)
      exact ⟨m + 1, Nat.succ_le_succ hm_le, by rw [hm_eq, pow_succ']⟩
private lemma eq_map_of_mul_X_sub_one_pow :
    ∀ (k : ℕ) {R : AlgC⟮X⟯[X]} {P : AlgC[X][X]},
      R * (Polynomial.X - 1) ^ k = P.map (algebraMap AlgC[X] AlgC⟮X⟯) →
      ∃ Q : AlgC[X][X], R = Q.map (algebraMap AlgC[X] AlgC⟮X⟯)
  | 0, _, P, h => ⟨P, by simpa using h⟩
  | k + 1, R, P, h => by
    have hroot : (P.map (algebraMap AlgC[X] AlgC⟮X⟯)).IsRoot 1 := by
      rw [Polynomial.IsRoot, ← h]; simp [zero_pow (Nat.succ_ne_zero k)]
    obtain ⟨P', hP'⟩ := Polynomial.dvd_iff_isRoot.mpr (IsFractionRing.injective AlgC[X] AlgC⟮X⟯
      (by simpa [Polynomial.eval_map, map_zero] using hroot))
    refine eq_map_of_mul_X_sub_one_pow k (P := P')
      (mul_right_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : AlgC⟮X⟯)) ?_)
    rw [← show P.map (algebraMap AlgC[X] AlgC⟮X⟯) = P'.map (algebraMap AlgC[X] AlgC⟮X⟯) *
        (Polynomial.X - 1) by rw [hP', Polynomial.C_1, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, mul_comm], ← h, pow_succ, mul_assoc]
private lemma haddadNeg_coeffPoles (n : ℕ) : ratFuncCoeffPoles (haddadNeg n) = ∅ := by
  let sub := algebraMap AlgC[X] AlgC⟮X⟯; obtain ⟨d, P, _, hR⟩ := haddadNeg_prop n
  obtain ⟨m, hm_le, hm_eq⟩ := monic_eq_X_sub_one_pow d (RatFunc.monic_denom (haddadNeg n))
    (denom_dvd_of_div ((Polynomial.monic_X_sub_C _).pow d).ne_zero hR)
  have hnm := ratFunc_num_mul_eq (p := P.map sub)
    ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero
  simp only [Polynomial.C_1] at hnm; rw [← hR, hm_eq] at hnm
  have hm_ne : ((Polynomial.X - 1 : AlgC⟮X⟯[X]) ^ m) ≠ 0 := by
    simpa only [Polynomial.C_1] using ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow m).ne_zero
  obtain ⟨Q, hQ⟩ := eq_map_of_mul_X_sub_one_pow (d - m) (mul_right_cancel₀ hm_ne
    (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm_le, hnm]))
  have hden_map : (haddadNeg n).denom = ((Polynomial.X - 1 : AlgC[X][X]) ^ m).map sub := by
    simp [hm_eq, sub]
  ext y; simp only [Set.mem_empty_iff_false, mem_ratFuncCoeffPoles_iff, hQ, hden_map,
    Polynomial.coeff_map, mem_ratFuncPoles_iff, sub, RatFunc.denom_algebraMap, map_one,
    one_ne_zero, exists_const, or_self]

/-- Rational factors $R_k^\sharp(t, y) \in \overline{\mathbb{Q}}(y)(t)$ for Haddad's quartet
$\mathcal{K}^\sharp$. -/
def haddadSharpR (k : ℤ) : AlgC⟮X⟯⟮X⟯ :=
  if 0 ≤ k then algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (haddadPolyPos k.toNat)
  else haddadNeg (-k - 1).toNat
@[simp] theorem haddadSharpR_zero :
    haddadSharpR 0 = RatFunc.C ((RatFunc.X + 2) / RatFunc.X) + RatFunc.X ^ 2 := by
  simp [haddadSharpR, haddadPolyPos, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
theorem haddadSharpR_ne_zero (k : ℤ) : haddadSharpR k ≠ 0 := by
  rw [haddadSharpR]; split_ifs
  · exact RatFunc.algebraMap_ne_zero (haddadPolyPos_ne_zero _)
  · obtain ⟨d, P, hP0, hR⟩ := haddadNeg_prop (-k - 1).toNat; rw [hR]
    refine div_ne_zero (RatFunc.algebraMap_ne_zero fun h0 ↦ hP0 ?_)
      (RatFunc.algebraMap_ne_zero ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero)
    rw [show P = 0 from Polynomial.map_injective _ (IsFractionRing.injective AlgC[X] AlgC⟮X⟯)
      (by simpa using h0), Polynomial.eval_zero]
theorem haddadSharpR_ode (k : ℤ) :
    RatFunc.C (RatFunc.X : AlgC⟮X⟯) * haddadSharpR (k + 1) +
      RatFunc.X * RatFunc.deriv (haddadSharpR (k + 1)) = (1 - RatFunc.X) * haddadSharpR k := by
  by_cases hk : 0 ≤ k
  · simp only [haddadSharpR, hk, show 0 ≤ k + 1 by omega, ↓reduceIte,
      show (k + 1).toNat = k.toNat + 1 by omega, haddadPolyPos]
    rw [RatFunc.deriv_algebraMap, ← RatFunc.algebraMap_C (RatFunc.X : AlgC⟮X⟯), ← map_mul,
      ← RatFunc.algebraMap_X (K := AlgC⟮X⟯), ← map_mul, ← map_add, haddadPolyPosStep_ode,
      map_mul, map_sub, map_one, RatFunc.algebraMap_X]
  · by_cases hk1 : k = -1
    · subst hk1; simp only [haddadSharpR, show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte,
        show (-(-1 : ℤ) - 1).toNat = 0 by rfl, neg_add_cancel, le_refl, Int.toNat_zero, haddadNeg]
      rw [mul_div_cancel₀ _ (one_sub_ratFunc_X_ne_zero (K := AlgC⟮X⟯)), RatFunc.deriv_algebraMap]
      simp only [haddadPolyPos, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, Polynomial.derivative_C, zero_add, Polynomial.derivative_X_pow,
        Nat.cast_ofNat, map_ofNat]
      rw [mul_add, ← map_mul RatFunc.C, mul_div_cancel₀ _ RatFunc.X_ne_zero, map_add RatFunc.C,
        map_ofNat]; ring
    · simp only [haddadSharpR, hk, show ¬ (0 : ℤ) ≤ k + 1 by omega, ↓reduceIte,
        show (-k - 1).toNat = (-(k + 1) - 1).toNat + 1 by omega, haddadNeg,
        mul_div_cancel₀ _ (one_sub_ratFunc_X_ne_zero (K := AlgC⟮X⟯))]
theorem haddadSharpR_denom_dvd (k : ℤ) :
    ∃ d : ℕ, (haddadSharpR k).denom ∣ (Polynomial.X - 1) ^ d := by
  rw [haddadSharpR]; split_ifs
  · exact ⟨0, (RatFunc.denom_dvd (one_ne_zero (α := AlgC⟮X⟯[X]))).mpr
      ⟨haddadPolyPos k.toNat, by simp⟩⟩
  · obtain ⟨d, _, _, hR⟩ := haddadNeg_prop (-k - 1).toNat
    exact ⟨d, denom_dvd_of_div ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero hR⟩
theorem haddadSharpDomainY_subset (k : ℤ) :
    haddadSharpDomainY k ⊆ (ratFuncCoeffPoles (haddadSharpR k))ᶜ := by
  intro y hy; rw [haddadSharpR]; split_ifs with hk
  · rw [Set.mem_compl_iff, not_mem_ratFuncCoeffPoles_iff, RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap]; have hsub := (haddadPolyPos_coeff_prop k.toNat).2 y
      (by simpa [Int.toNat_of_nonneg hk] using hy)
    exact ⟨fun i ↦ by simpa [mem_ratFuncPoles_iff, mem_ratFuncAvoidSubring_iff] using hsub i,
      fun i ↦ by rw [Polynomial.coeff_one]; split_ifs <;> simp⟩
  · rw [Set.mem_compl_iff, haddadNeg_coeffPoles]; exact Set.notMem_empty y
private lemma haddadSharpR_denom_ne_zero (k : ℤ) {y t : ℂ} (hy : y ∈ haddadSharpDomainY k)
    (ht : t ∈ kolbergDomain) :
    Polynomial.aeval t (polyEvalYComplex y (haddadSharpR k).denom) ≠ 0 ∧
      Polynomial.aeval t (ratFuncEvalYComplex (haddadSharpR k) y).denom ≠ 0 :=
  aeval_polyEvalYComplex_denom_ne_zero (haddadSharpR_denom_dvd k).choose_spec
    (haddadSharpDomainY_subset k hy) fun h ↦
      Quartet.one_sub_ne_zero_of_kd ht (by rw [h, sub_self])

/-- Explicit formula $G_0^\sharp(t, y) = (1 + 2/y + t^2) e^{y t}$ on `kolbergDomain`. -/
theorem haddadSharpG_zero {y : ℂ} (hy : y ∈ haddadSharpDomainY 0) {t : ℂ}
    (ht : t ∈ kolbergDomain) :
    haddadSharpQuartet.G 0 t y = (1 + 2 / y + t ^ 2) * Complex.exp (y * t) := by
  have hy0 : y ≠ 0 := by simpa using hy 0 (by omega)
  have hG : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 + 2 / y + z ^ 2) * Complex.exp (y * z))
      kolbergDomain := (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).mul
        (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  have hev := tsum_egf_mul_exp_neg_eq_of_associated
    (by ext n; exact (associatedToOrigSeq_haddadSharpV (fun k hk ↦ hy k (by omega)) n).symm :
      haddadSharpU y = associatedToOrigSeq (haddadSharpV y))
    (fun r hr0 _ ↦ (summable_haddadSharpTerm 0 y (x := (r : ℂ))
      (by simpa [Real.norm_of_nonneg hr0])).norm.congr fun n ↦ by
      simp [haddadSharpTerm_zero_k_eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0])
    hG ⟨1, zero_lt_one, fun z _ ↦ hasSum_haddadSharpV_egf hy0 z⟩ ht
  rw [haddadSharpQuartet_G, haddadSharpH_def]; simpa only [haddadSharpTerm_zero_k_eq] using hev

/-- Explicit formula $F_0^\sharp(t, y) = (1 + 2/y + t^2) t^y$ on `kolbergDomain`. -/
theorem haddadSharpF_zero {y : ℂ} (hy : y ∈ haddadSharpDomainY 0) {t : ℂ}
    (ht : t ∈ kolbergDomain) : haddadSharpQuartet.F 0 t y = (1 + 2 / y + t ^ 2) * t ^ y := by
  rw [haddadSharpQuartet.F_eq_cpow_mul_exp_mul_G (by simpa using hy) ht, haddadSharpG_zero hy ht,
    mul_assoc (t ^ y), mul_left_comm (Complex.exp (-y * t)), ← Complex.exp_add,
    show -y * t + y * t = 0 by ring, Complex.exp_zero, mul_one]; ring

private lemma ratFuncEvalXY_haddadSharpR_zero {y : ℂ} (hy : y ≠ 0) (t : ℂ) :
    ratFuncEvalXY (haddadSharpR 0) t y = 1 + 2 / y + t ^ 2 := by
  have hev0 : RatFunc.eval (algebraMap AlgC ℂ) y ((RatFunc.X + 2) / (RatFunc.X : AlgC⟮X⟯)) =
      1 + 2 / y := by
    rw [show (RatFunc.X + 2) / (RatFunc.X : AlgC⟮X⟯) = algebraMap AlgC[X] AlgC⟮X⟯
        (Polynomial.X + 2) / algebraMap AlgC[X] AlgC⟮X⟯ Polynomial.X by
      simp [RatFunc.algebraMap_X, map_ofNat],
      (ratFunc_eval_div_poly (algebraMap AlgC ℂ) y _ _ (by simpa using hy)).2]
    simp; field_simp [hy]
  have h1 : polyEvalYComplex y (1 : AlgC⟮X⟯[X]) = 1 := by
    ext i; rw [polyEvalYComplex_coeff, Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs <;> simp [RatFunc.eval_zero, RatFunc.eval_one]
  have hp : polyEvalYComplex y (Polynomial.C ((RatFunc.X + 2) / (RatFunc.X : AlgC⟮X⟯)) +
      Polynomial.X ^ 2) = Polynomial.C (1 + 2 / y) + Polynomial.X ^ 2 := by
    ext i; rw [polyEvalYComplex_coeff]; simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_X_pow]; rcases i with _ | _ | _ | i <;> simp [hev0, RatFunc.eval_zero]
  rw [ratFuncEvalXY_def, haddadSharpR_zero, ratFuncEvalYComplex_def,
    show RatFunc.C ((RatFunc.X + 2) / (RatFunc.X : AlgC⟮X⟯)) + RatFunc.X ^ 2 = algebraMap
      AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (Polynomial.C ((RatFunc.X + 2) / RatFunc.X) + Polynomial.X ^ 2) by
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X],
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h1, hp, map_one, div_one,
    RatFunc.eval_algebraMap]; simp
private lemma analyticAt_poly_eval₂ {K : Type*} [Field K] (f : K →+* ℂ) (p : K[X]) (t : ℂ) :
    AnalyticAt ℂ (fun z ↦ Polynomial.eval₂ f z p) t := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simpa only [Polynomial.eval₂_add, Pi.add_def] using hp.add hq
  | monomial n a => simp only [Polynomial.eval₂_monomial]; fun_prop
private lemma analyticAt_ratFunc_eval₂ {K : Type} [Field K] (f : K →+* ℂ) (g : K⟮X⟯) {t : ℂ}
    (ht : Polynomial.eval₂ f t g.denom ≠ 0) : AnalyticAt ℂ (fun z ↦ RatFunc.eval f z g) t := by
  simpa only [RatFunc.eval, Pi.div_def] using
    (analyticAt_poly_eval₂ f g.num t).div (analyticAt_poly_eval₂ f g.denom t) ht
private lemma analyticAt_ratFuncEvalXY (R : AlgC⟮X⟯⟮X⟯) {t y : ℂ}
    (ht : Polynomial.aeval t (ratFuncEvalYComplex R y).denom ≠ 0) :
    AnalyticAt ℂ (fun z ↦ ratFuncEvalXY R z y) t :=
  (funext fun z ↦ ratFuncEvalXY_def R z y) ▸
    analyticAt_ratFunc_eval₂ _ _ (by simpa [Polynomial.aeval_def] using ht)
private lemma hasDerivAt_exp_mul_ratFunc (k : ℤ) {y : ℂ} (hy : y ∈ haddadSharpDomainY k)
    {t : ℂ} (ht : t ∈ kolbergDomain) :
    HasDerivAt (fun z ↦ Complex.exp (y * z) * ratFuncEvalXY (haddadSharpR k) z y)
      (Complex.exp (y * t) * (y * ratFuncEvalXY (haddadSharpR k) t y +
        RatFunc.eval (RingHom.id ℂ) t (RatFunc.deriv (ratFuncEvalYComplex (haddadSharpR k) y))))
      t := by
  simp only [ratFuncEvalXY_def]; exact ((by simpa [mul_comm y] using
    ((hasDerivAt_id t).const_mul y).cexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (y * z))
      (y * Complex.exp (y * t)) t).mul (hasDerivAt_ratFunc_eval (ratFuncEvalYComplex
        (haddadSharpR k) y) (haddadSharpR_denom_ne_zero k hy ht).2)).congr_deriv (by ring)
private lemma exp_mul_ratFunc_rel5 (k : ℤ) {y : ℂ}
    (hy : y ∈ haddadSharpDomainY k ∩ haddadSharpDomainY (k + 1)) {t : ℂ}
    (ht : t ∈ kolbergDomain) : (t / (1 - t)) * deriv (fun z ↦ Complex.exp (y * z) *
        ratFuncEvalXY (haddadSharpR (k + 1)) z y) t +
      y * (Complex.exp (y * t) * ratFuncEvalXY (haddadSharpR (k + 1)) t y) =
      Complex.exp (y * t) * ratFuncEvalXY (haddadSharpR k) t y := by
  have hode := ratFuncEvalYComplex_ode_eval (haddadSharpR_ode k)
    (haddadSharpDomainY_subset (k + 1) hy.2) (haddadSharpDomainY_subset k hy.1)
    (by simpa using (haddadSharpR_denom_ne_zero (k + 1) hy.2 ht).1)
    (by simpa using (haddadSharpR_denom_ne_zero k hy.1 ht).1)
  rw [(hasDerivAt_exp_mul_ratFunc (k + 1) hy.2 ht).deriv]
  simp only [ratFuncEvalXY_def]; field_simp [Quartet.one_sub_ne_zero_of_kd ht]
  linear_combination hode
private lemma haddadSharpG_eq_exp_mul_ratFunc_of_not_negNat {y : ℂ}
    (hy : ∀ n : ℕ, y ≠ -(n : ℂ)) (k : ℤ) {t : ℂ} (ht : t ∈ kolbergDomain) :
    haddadSharpQuartet.G k t y = Complex.exp (y * t) * ratFuncEvalXY (haddadSharpR k) t y := by
  have hy_all : ∀ j : ℤ, y ∈ haddadSharpDomainY j := fun j n _ ↦ hy n
  have hy_allQ : ∀ j : ℤ, y ∈ haddadSharpQuartet.domainY j := fun j ↦ by simpa using hy_all j
  have hbase : ∀ z ∈ kolbergDomain, haddadSharpQuartet.G 0 z y =
      Complex.exp (y * z) * ratFuncEvalXY (haddadSharpR 0) z y := fun z hz ↦ by
    rw [haddadSharpG_zero (hy_all 0) hz, ratFuncEvalXY_haddadSharpR_zero (by simpa using hy 0),
      mul_comm]
  rcases le_total 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk; clear hk; induction m generalizing t with
    | zero => exact hbase t ht
    | succ m ih =>
      let D : ℂ → ℂ := fun z ↦ haddadSharpQuartet.G (m + 1 : ℕ) z y -
        Complex.exp (y * z) * ratFuncEvalXY (haddadSharpR (m + 1 : ℕ)) z y
      have hD_an : AnalyticOnNhd ℂ D kolbergDomain :=
        (haddadSharpQuartet.analytic_G (m + 1 : ℕ) (hy_allQ _)).sub
          ((analyticOnNhd_const.mul analyticOnNhd_id).cexp.mul fun z hz ↦
            analyticAt_ratFuncEvalXY _ (haddadSharpR_denom_ne_zero (m + 1 : ℕ) (hy_all _) hz).2)
      refine sub_eq_zero.mp (analytic_ode_five_k_unique hD_an hy (fun z hz ↦ ?_) t ht)
      have hG5 := haddadSharpQuartet.rel5 (k := (m : ℤ)) ⟨hy_allQ _, hy_allQ _⟩ hz
      have hE5 := exp_mul_ratFunc_rel5 (m : ℤ) ⟨hy_all _, hy_all _⟩ hz
      rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hG5 hE5
      rw [deriv_fun_sub (haddadSharpQuartet.analytic_G (m + 1 : ℕ) (hy_allQ _) z
          hz).differentiableAt (hasDerivAt_exp_mul_ratFunc (m + 1 : ℕ) (hy_all _)
          hz).differentiableAt]; dsimp only [D]; linear_combination hG5 - hE5 + ih hz
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
    rw [show k = -(m : ℤ) by omega]; clear hk hm; induction m generalizing t with
    | zero => simpa using hbase t ht
    | succ m ih =>
      have hG5 := haddadSharpQuartet.rel5 (k := -((m + 1 : ℕ) : ℤ)) ⟨hy_allQ _, hy_allQ _⟩ ht
      have hE5 := exp_mul_ratFunc_rel5 (-((m + 1 : ℕ) : ℤ)) ⟨hy_all _, hy_all _⟩ ht
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; omega] at hG5 hE5
      rw [← hG5, ← hE5, Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (isOpen_kolbergDomain.mem_nhds ht) fun z hz ↦ ih hz), ih ht]

/-- Rationality identity $G_k^\sharp(t, y) = e^{y t} R_k^\sharp(t, y)$ for all $k \in \mathbb{Z}$,
$y \in Y_k^\sharp$, and $t \in \mathrm{kolbergDomain}$. -/
theorem haddadSharpG_eq_exp_mul_ratFunc (k : ℤ) {y : ℂ} (hy : y ∈ haddadSharpDomainY k)
    {t : ℂ} (ht : t ∈ kolbergDomain) :
    haddadSharpQuartet.G k t y = Complex.exp (y * t) * ratFuncEvalXY (haddadSharpR k) t y := by
  let x := t * Complex.exp (-t); have hx : ‖x‖ < Real.exp (-1) := ht.2; let N := k.natAbs + 4
  obtain ⟨C, _, r', hr'_gt, hr'_lt, hbd⟩ := haddadSharpTerm_pow_bound k 0 y (norm_nonneg x) hx
  have hterm_cont : ∀ n ∈ Finset.range N, ContinuousAt (fun w : ℂ ↦ haddadSharpTerm k n x w) y :=
    fun n _ ↦ (((by fun_prop : ContinuousAt (fun w : ℂ ↦
      (w + 2) * (w ^ 2 + 2 * (n : ℂ) * w + 2 * (n : ℂ) ^ 2 - (n : ℂ))) y).mul
      ((continuousAt_id.add continuousAt_const).zpow₀ _ (by
        by_cases hexp : 0 ≤ (n : ℤ) - k - 3
        · exact Or.inr hexp
        · exact Or.inl fun h ↦ hy n (by omega)
            (by simpa using eq_neg_of_add_eq_zero_left h)))).mul
      (continuousAt_const (y := x ^ n)) |>.div_const (n.factorial : ℂ)).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [haddadSharpTerm_def])
  have htail_cont : ContinuousAt (fun w : ℂ ↦ ∑' n : ℕ, haddadSharpTerm k (n + N) x w) y := by
    refine (continuousOn_tsum (u := fun n : ℕ ↦ C * Real.treeSeriesTerm (n + N) r') (fun n ↦ ?_)
      (((Real.summable_treeSeriesTerm (by
          rw [abs_of_nonneg ((norm_nonneg x).trans hr'_gt.le)]; exact hr'_lt)).comp_injective
        (add_left_injective N)).mul_left C)
      (fun n w hw ↦ by
        simpa only [pow_zero, one_mul] using hbd (n + N) (by omega) x w le_rfl
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)) :
        ContinuousOn (fun w : ℂ ↦ ∑' n : ℕ, haddadSharpTerm k (n + N) x w)
          (Metric.closedBall y 1)).continuousAt (Metric.closedBall_mem_nhds y one_pos)
    let m := n + N; have hm : (((((m : ℤ) - k - 3).toNat : ℕ) : ℤ)) = (m : ℤ) - k - 3 :=
      Int.toNat_of_nonneg (by omega)
    exact (by fun_prop : Continuous fun w : ℂ ↦ (w + 2) * (w ^ 2 + 2 * (m : ℂ) * w +
        2 * (m : ℂ) ^ 2 - (m : ℂ)) * (w + (m : ℂ)) ^ ((m : ℤ) - k - 3).toNat *
        x ^ m / (m.factorial : ℂ)).continuousOn.congr fun w _ ↦ by
      conv_lhs => rw [haddadSharpTerm_def, ← hm, zpow_natCast]
  have hf₁ : ContinuousAt (fun w : ℂ ↦ haddadSharpQuartet.G k t w) y := by
    rw [show (fun w : ℂ ↦ haddadSharpQuartet.G k t w) = fun w : ℂ ↦
        (∑ n ∈ Finset.range N, haddadSharpTerm k n x w) + ∑' n : ℕ, haddadSharpTerm k (n + N) x w
        from funext fun w ↦ (haddadSharpQuartet_G k t w).symm ▸ (haddadSharpH_def k x w).symm ▸
          ((summable_haddadSharpTerm k w hx).sum_add_tsum_nat_add N).symm]
    exact (continuousAt_fun_sum (Finset.range N) hterm_cont).add htail_cont
  have hf₂ : ContinuousAt
      (fun w : ℂ ↦ Complex.exp (w * t) * ratFuncEvalXY (haddadSharpR k) t w) y :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ Complex.exp (w * t)) y).mul
      (continuousAt_ratFuncEvalXY_of_denom_ne_zero (haddadSharpR k)
        (haddadSharpDomainY_subset k hy) (haddadSharpR_denom_ne_zero k hy ht).1)
  refine continuousAt_eq_of_open_diff_finite Metric.isOpen_ball (Metric.mem_ball_self one_pos)
    ((Finset.range (Nat.floor ‖y‖ + 2)).image fun n : ℕ ↦ -(n : ℂ)).finite_toSet hf₁ hf₂
    fun w ⟨hw_ball, hw_not⟩ ↦ haddadSharpG_eq_exp_mul_ratFunc_of_not_negNat (fun n hn ↦ by
      by_cases hle : n < Nat.floor ‖y‖ + 2
      · exact hw_not (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hle, hn.symm⟩))
      · have h1 : ‖w‖ < ‖y‖ + 1 := by
          linarith [norm_le_norm_sub_add w y, Complex.dist_eq w y ▸ Metric.mem_ball.mp hw_ball]
        have h2 : (Nat.floor ‖y‖ : ℝ) + 2 ≤ ‖w‖ := by
          rw [← (by simp [hn] : (n : ℝ) = ‖w‖)]; exact_mod_cast (by omega : Nat.floor ‖y‖ + 2 ≤ n)
        linarith [Nat.lt_floor_add_one ‖y‖]) k ht

/-- Haddad's quartet $\mathcal{K}^\sharp$ packaged as a `FertileQuartet`. -/
def haddadSharpFertileQuartet : FertileQuartet where
  toQuartet := haddadSharpQuartet; R := haddadSharpR; R_ne_zero := haddadSharpR_ne_zero
  domainY_subset k := by simpa [haddadSharpQuartet_domainY] using haddadSharpDomainY_subset k
  domainY_cofinite k := by simpa [haddadSharpQuartet_domainY] using haddadSharpDomainY_cofinite k
  F_eq_ratFunc k y hy t ht _ := by
    have hy' : y ∈ haddadSharpDomainY k := by simpa using hy
    rw [haddadSharpQuartet.F_eq_cpow_mul_exp_mul_G hy ht.1,
      haddadSharpG_eq_exp_mul_ratFunc k hy' ht.1, mul_assoc, ← mul_assoc (Complex.exp (-y * t)),
      ← Complex.exp_add, show -y * t + y * t = 0 by ring, Complex.exp_zero, one_mul]
@[simp] theorem haddadSharpFertileQuartet_toQuartet :
    haddadSharpFertileQuartet.toQuartet = haddadSharpQuartet := by rfl
@[simp] theorem haddadSharpFertileQuartet_R (k : ℤ) :
    haddadSharpFertileQuartet.R k = haddadSharpR k := by rfl
end HaddadSharpQuartet

section LinearCombinationAndDiesis
private lemma iteratedDeriv_tsum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖c n‖ * r ^ n) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ ∑' m : ℕ, c m * z ^ m) 0 = (n.factorial : ℂ) * c n := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR)
    (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ FormalMultilinearSeries.le_radius_of_summable_norm
      p (by simpa [p, FormalMultilinearSeries.ofScalars_norm] using hc r r.coe_nonneg (by
        rwa [ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at
          hr))))
  rw [← show p.sum = fun z : ℂ ↦ ∑' m : ℕ, c m * z ^ m from funext fun z ↦
      tsum_congr fun m ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul],
    iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul (1 : ℂ) n,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one, nsmul_eq_mul]
private lemma analytic_eq_zero_of_iteratedDeriv_zero {s : Set ℂ} (hs : IsPreconnected s)
    (hs0 : (0 : ℂ) ∈ s) {D : ℂ → ℂ} (hD : AnalyticOnNhd ℂ D s)
    (hiter : ∀ n : ℕ, iteratedDeriv n D 0 = 0) {z : ℂ} (hz : z ∈ s) : D z = 0 := by
  refine hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero hs hs0
    (analyticOrderAt_eq_top.mp ?_) hz
  by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  exact Nat.not_succ_le_self m (Nat.cast_le.mp <| hm.symm ▸
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hD 0 hs0)).mpr fun i _ ↦ hiter i)
private lemma iteratedDeriv_eq_on_ball {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, f z = g z) (n : ℕ) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 :=
  Filter.EventuallyEq.iteratedDeriv_eq n (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) h)
private lemma iteratedDeriv_id_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : ∀ n : ℕ,
    iteratedDeriv n (fun z : ℂ ↦ z * f z) 0 =
      if n = 0 then 0 else (n : ℂ) * iteratedDeriv (n - 1) f 0
  | 0 => by simp
  | n + 1 => by
    rw [iteratedDeriv_fun_mul contDiffAt_fun_id hf.contDiffAt, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_eq_zero fun _ _ ↦ by rw [iteratedDeriv_fun_id]; simp]
    simp [iteratedDeriv_fun_id]
private lemma iteratedDeriv_const_mul_pow_zero {c : ℂ} {d m : ℕ} (hm : d < m) :
    iteratedDeriv m (fun z : ℂ ↦ c * z ^ d) 0 = 0 := by
  rw [show (fun z : ℂ ↦ c * z ^ d) = fun z ↦ ∑' j : ℕ, (if j = d then c else 0) * z ^ j from
      funext fun z ↦ Eq.symm (by rw [tsum_eq_single d fun j hj ↦ by simp [hj]]; simp),
    iteratedDeriv_tsum_pow_zero zero_lt_one fun _ _ _ ↦ summable_of_ne_finset_zero (s := {d})
      fun j hj ↦ by simp [Finset.mem_singleton.not.mp hj]]; simp [hm.ne']
private lemma iteratedDeriv_haddadSharpH_zero (k : ℤ) (y : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ haddadSharpH k z y) 0 =
      (m.factorial : ℂ) * haddadSharpTerm k m 1 y := by
  rw [show (fun z : ℂ ↦ haddadSharpH k z y) = fun z ↦ ∑' j : ℕ, haddadSharpTerm k j 1 y * z ^ j
      from funext fun z ↦ haddadSharpH_def k z y ▸ tsum_congr fun j ↦ by
        simp [haddadSharpTerm_def]; ring,
    iteratedDeriv_tsum_pow_zero (Real.exp_pos (-1)) fun r hr0 _ ↦ (summable_haddadSharpTerm k y
      (x := (r : ℂ)) (by simpa [Real.norm_of_nonneg hr0])).norm.congr fun j ↦ by
      simp [haddadSharpTerm_def, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]; ring]
private lemma iteratedDeriv_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (F : ι → ℂ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (m : ℕ) :
    iteratedDeriv m (fun z ↦ ∑ i ∈ s, c i * F i z) 0 =
      ∑ i ∈ s, c i * iteratedDeriv m (F i) 0 := by
  rw [show (fun z ↦ ∑ i ∈ s, c i * F i z) = ∑ i ∈ s, fun z ↦ c i * F i z from
      funext fun z ↦ (Finset.sum_apply z s (fun i w ↦ c i * F i w)).symm,
    iteratedDeriv_sum fun i hi ↦ contDiffAt_const.mul (hF i hi).contDiffAt]
  exact Finset.sum_congr rfl fun i hi ↦ iteratedDeriv_const_mul (c i) (hF i hi).contDiffAt
private lemma ratFunc_eval_X_zpow.{u} {K L : Type u} [Field K] [Field L] (f : K →+* L)
    {t : L} (ht : t ≠ 0) (m : ℤ) :
    Polynomial.eval₂ f t ((RatFunc.X : K⟮X⟯) ^ m).denom ≠ 0 ∧
      RatFunc.eval f t ((RatFunc.X : K⟮X⟯) ^ m) = t ^ m := by
  rcases Int.eq_nat_or_neg m with ⟨d, rfl | rfl⟩
  · simpa [map_pow, RatFunc.algebraMap_X, zpow_natCast] using
      ratFunc_eval_div_poly f t (Polynomial.X ^ d) 1 (by simp)
  · simpa [map_pow, RatFunc.algebraMap_X, zpow_neg, zpow_natCast, one_div] using
      ratFunc_eval_div_poly f t 1 (Polynomial.X ^ d) (by simpa using pow_ne_zero d ht)
private lemma eval₂_denom_C_mul_ne_zero.{u} {K L : Type u} [Field K] [Field L] (f : K →+* L)
    {a : L} (c : K) {g : K⟮X⟯} (hg : Polynomial.eval₂ f a g.denom ≠ 0) :
    Polynomial.eval₂ f a (RatFunc.C c * g).denom ≠ 0 := by
  obtain ⟨_, hk⟩ := denom_dvd_of_div (mul_ne_zero (RatFunc.denom_ne_zero _)
    (RatFunc.denom_ne_zero _)) (ratFunc_mul_eq (RatFunc.C c) g)
  exact fun h0 ↦ hg (by simpa [RatFunc.denom_C, h0] using congrArg (Polynomial.eval₂ f a) hk)
private lemma ratFunc_eval_sum_C_mul.{u} {K L : Type u} [Field K] [Field L] (f : K →+* L)
    {ι : Type*} (s : Finset ι) (c : (i : ι) → i ∈ s → K) (R : ι → K⟮X⟯) (t : L)
    (hden : ∀ i ∈ s, Polynomial.eval₂ f t (R i).denom ≠ 0) :
    RatFunc.eval f t (∑ i ∈ s.attach, RatFunc.C (c i.1 i.2) * R i.1) =
      ∑ i ∈ s.attach, f (c i.1 i.2) * RatFunc.eval f t (R i.1) := by
  rw [(ratFunc_eval_sum f t s.attach _ fun i _ ↦ eval₂_denom_C_mul_ne_zero f _ (hden i.1 i.2)).2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RatFunc.eval_mul f t (by simp [RatFunc.denom_C]) (hden i.1 i.2), RatFunc.eval_C]
private lemma toAlgPoly (P : Polynomial ℂ) (hP : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ P₀ : AlgC[X], P₀.map (algebraMap AlgC ℂ) = P := by
  let P₀ : AlgC[X] := ∑ i ∈ P.support,
    Polynomial.C (⟨P.coeff i, mem_algebraicClosure_iff.mpr (hP i)⟩ : AlgC) * Polynomial.X ^ i
  refine ⟨P₀, by
    ext i
    rw [Polynomial.coeff_map, show P₀ = _ from rfl, coeff_sum_C_mul_X_pow]
    split_ifs with h <;> [rfl; exact (Polynomial.notMem_support_iff.mp h).symm]⟩
private lemma false_of_poly_aeval_shift_zero (Q : Polynomial ℂ) (hQ : Q ≠ 0) (c : ℂ) (M : ℕ)
    (hz : ∀ j : ℕ, Polynomial.aeval (c + ((j + M : ℕ) : ℂ)) Q = 0) : False :=
  (Set.infinite_range_of_injective (f := fun j : ℕ ↦ c + ((j + M : ℕ) : ℂ)) fun a b h ↦
    Nat.add_right_cancel (Nat.cast_injective (by linear_combination h :
      ((a + M : ℕ) : ℂ) = ((b + M : ℕ) : ℂ))))
    ((finite_aeval_zero Q hQ).subset fun _ ⟨j, hj⟩ ↦ hj ▸ hz j)

/-- Absolute summability of each summand series in `haddad_sharp_linearComb_transcendental` on
`‖x‖ < e⁻¹`. -/
theorem haddad_sharp_linearComb_summable (k : ℤ) (r : ℚ) {x : ℂ}
    (hx_norm : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦
      ((r : ℂ) + 2) * ((r : ℂ) ^ 2 + 2 * (n : ℂ) * (r : ℂ) + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
        ((r : ℂ) + (n : ℂ)) ^ ((n : ℤ) - k - 3) * x ^ n / (n.factorial : ℂ) :=
  summable_haddadSharpTerm k (r : ℂ) hx_norm

/-- **Haddad's linear-combination transcendence theorem**: for rational $r \notin -\mathbb{N}$,
finite $I \subset \mathbb{Z}$, algebraic $A : \mathbb{Z} \to \mathbb{C}$ not all zero on $I$,
and nonzero algebraic $x \in \mathbb{C}$ with $\|x\| < e^{-1}$, the linear combination
$\sum_{k \in I} A_k K_k^\sharp(x, r)$ is transcendental over $\mathbb{Q}$. -/
theorem haddad_sharp_linearComb_transcendental (r : ℚ) (hr : ∀ n : ℕ, r ≠ -(n : ℚ))
    (I : Finset ℤ) (A : ℤ → ℂ) (hA : ∀ k ∈ I, IsAlgebraic ℚ (A k)) (hAne : ∃ k ∈ I, A k ≠ 0)
    {x : ℂ} (hx0 : x ≠ 0) (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (∑ k ∈ I, A k * x ^ (r : ℂ) * ∑' n : ℕ,
      ((r : ℂ) + 2) * ((r : ℂ) ^ 2 + 2 * (n : ℂ) * (r : ℂ) + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
        ((r : ℂ) + (n : ℂ)) ^ ((n : ℤ) - k - 3) * x ^ n / (n.factorial : ℂ)) := by
  let toA := fun (k : ℤ) (hk : k ∈ I) ↦ (⟨A k, mem_algebraicClosure_iff.mpr (hA k hk)⟩ : AlgC)
  let g : AlgC⟮X⟯ :=
    ∑ k ∈ I.attach, RatFunc.C (toA k.1 k.2) * ratFuncEvalYAlg (haddadSharpR k.1) r
  have hr_dom (k : ℤ) : (r : ℂ) ∈ haddadSharpQuartet.domainY k := by
    simpa using fun n _ hm ↦ hr n (by exact_mod_cast hm)
  have hnot_exc : ¬ ∃ (n : ℤ) (c : AlgC),
      g = RatFunc.C c * (RatFunc.X : AlgC⟮X⟯) ^ (-n) ∧ (c = 0 ∨ r = (n : ℚ)) := by
    rintro ⟨n, c, hg_eq, hcr⟩; let c' : ℂ := algebraMap AlgC ℂ c
    let f : ℂ → ℂ := fun z ↦ ∑ k ∈ I, A k * haddadSharpH k z (r : ℂ)
    have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 (Real.exp (-1))) := Finset.analyticOnNhd_fun_sum
      I fun k _ ↦ analyticOnNhd_const.mul (analyticOnNhd_haddadSharpH k (r : ℂ))
    have hf_ball : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) \ {0},
        f z = Complex.exp ((r : ℂ) * treeSeries z) * (c' * (treeSeries z) ^ (-n)) := by
      intro z ⟨hz_ball, hz0⟩
      have hzn : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      let t := treeSeries z; have ht_kd := treeSeries_mem_kolbergDomain hzn
      have hev_g : RatFunc.eval (algebraMap AlgC ℂ) t g =
          ∑ k ∈ I, A k * ratFuncEvalXY (haddadSharpR k) t (r : ℂ) := by
        dsimp only [g]; rw [ratFunc_eval_sum_C_mul (algebraMap AlgC ℂ) I toA
          (fun k ↦ ratFuncEvalYAlg (haddadSharpR k) r) t (fun k _ ↦ by
            have h := (haddadSharpR_denom_ne_zero k (by simpa using hr_dom k) ht_kd).2
            rwa [ratFuncEvalYComplex_denom_rat, Polynomial.aeval_def, Algebra.algebraMap_self,
              Polynomial.eval₂_map, RingHom.id_comp] at h),
          ← Finset.sum_attach I fun k ↦ A k * ratFuncEvalXY (haddadSharpR k) t (r : ℂ)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [toA, ratFuncEvalXY_rat_eq_eval_alg]
      have hxz := ratFunc_eval_X_zpow (algebraMap AlgC ℂ) (treeSeries_ne_zero hz0 hzn) (-n)
      calc f z = ∑ k ∈ I, A k * haddadSharpQuartet.G k t (r : ℂ) := Finset.sum_congr rfl
            fun k _ ↦ by rw [haddadSharpQuartet_G, treeSeries_mul_exp_neg hzn]
        _ = Complex.exp ((r : ℂ) * t) *
              ∑ k ∈ I, A k * ratFuncEvalXY (haddadSharpR k) t (r : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [haddadSharpG_eq_exp_mul_ratFunc k (by simpa using hr_dom k) ht_kd]; ring
        _ = Complex.exp ((r : ℂ) * t) * (c' * t ^ (-n)) := by rw [← hev_g, hg_eq,
            RatFunc.eval_mul _ _ (by simp [RatFunc.denom_C]) hxz.1, RatFunc.eval_C, hxz.2]
    obtain ⟨d, c'', hf_poly⟩ : ∃ (d : ℕ) (c'' : ℂ),
        ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)), f z = c'' * z ^ d := by
      by_cases hc0 : c' = 0
      · exact ⟨0, 0, fun z hz ↦ (continuousAt_eq_of_open_diff_finite Metric.isOpen_ball hz
          (Set.finite_singleton 0) (hf_an z hz).continuousAt continuousAt_const
          fun w hw ↦ by simp [hf_ball w hw, hc0]).trans (zero_mul _).symm⟩
      · have hr_eq : (r : ℂ) = (n : ℂ) := by
          exact_mod_cast hcr.resolve_left fun h0 ↦ hc0 (by simp [c', h0])
        have hf_zpow : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) \ {0}, f z = c' * z ^ (-n) :=
          fun z ⟨hz1, hz0⟩ ↦ by
            have hzn : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball] using hz1
            have hpow : z ^ (-n) = (treeSeries z) ^ (-n) * Complex.exp ((n : ℂ) * treeSeries z) :=
              by conv_lhs => rw [← treeSeries_mul_exp_neg hzn]
                 rw [mul_zpow, ← Complex.exp_int_mul, show ((-n : ℤ) : ℂ) * (-treeSeries z) =
                   (n : ℂ) * treeSeries z by push_cast; ring]
            rw [hf_ball z ⟨hz1, hz0⟩, hr_eq, hpow]; ring
        by_cases hn_pos : 0 < n
        · let p : ℕ := n.toNat
          have hc'_eq0 : 0 ^ p * f 0 = c' := continuousAt_eq_of_open_diff_finite
            Metric.isOpen_ball (Metric.mem_ball_self (Real.exp_pos (-1))) (Set.finite_singleton 0)
            ((continuousAt_id.pow p).mul (hf_an 0
              (Metric.mem_ball_self (Real.exp_pos (-1)))).continuousAt) continuousAt_const
            fun w ⟨hw1, hw0⟩ ↦ by
              dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
              rw [hf_zpow w ⟨hw1, hw0⟩, ← zpow_natCast, Int.toNat_of_nonneg hn_pos.le,
                ← mul_assoc, mul_comm (w ^ n), mul_assoc, ← zpow_add₀ hw0, add_neg_cancel,
                zpow_zero, mul_one]
          rw [zero_pow (by omega : p ≠ 0), zero_mul] at hc'_eq0; exact absurd hc'_eq0.symm hc0
        · refine ⟨(-n).toNat, c', fun z hz ↦ continuousAt_eq_of_open_diff_finite
            Metric.isOpen_ball hz (Set.finite_singleton 0) (hf_an z hz).continuousAt
            ((continuousAt_const (y := c')).mul (continuousAt_id.pow _)) fun w hw ↦ by
              dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
              rw [hf_zpow w hw, ← zpow_natCast, show ((-n).toNat : ℤ) = -n by omega]⟩
    have hiter_f : ∀ m : ℕ, d < m → ∑ k ∈ I, A k * ((r : ℂ) + 2) *
        ((r : ℂ) ^ 2 + 2 * (m : ℂ) * (r : ℂ) + 2 * (m : ℂ) ^ 2 - (m : ℂ)) *
        ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k - 3) = 0 := fun m hm ↦ by
      have h0 : iteratedDeriv m f 0 = 0 := (iteratedDeriv_eq_on_ball (Real.exp_pos (-1))
        hf_poly m).trans (iteratedDeriv_const_mul_pow_zero hm)
      rw [show f = fun z ↦ ∑ k ∈ I, A k * haddadSharpH k z (r : ℂ) from rfl,
        iteratedDeriv_sum_const_mul I A _ (fun k _ ↦ analyticOnNhd_haddadSharpH k (r : ℂ) 0
          (Metric.mem_ball_self (Real.exp_pos (-1)))) m] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_haddadSharpH_zero, haddadSharpTerm_def]; simp only [one_pow, mul_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    obtain ⟨k₀, hk₀, hAk₀⟩ := hAne; let k_max : ℤ := I.sup' ⟨k₀, hk₀⟩ id
    let Q : Polynomial ℂ := ∑ k ∈ I, Polynomial.C (A k) * Polynomial.X ^ (k_max - k).toNat
    have hQ : Q ≠ 0 := fun h0 ↦ hAk₀ <| by
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (k_max - k₀).toNat) h0
      rw [Polynomial.coeff_zero, show Q = _ from rfl, ← Polynomial.lcoeff_apply, map_sum] at hc
      simp_rw [Polynomial.lcoeff_apply] at hc
      rw [Finset.sum_eq_single k₀ (fun k hk _ ↦ by
        have : k ≤ k_max := Finset.le_sup' id hk; have : k₀ ≤ k_max := Finset.le_sup' id hk₀
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]) (fun h ↦ absurd hk₀ h)] at hc
      simpa using hc
    let M : ℕ := max (max (d + 1) 1) (max (k_max.toNat + 3) (Nat.ceil |-(r : ℝ)| + 1))
    refine false_of_poly_aeval_shift_zero Q hQ (r : ℂ) M fun j ↦ ?_; let m := j + M
    have hrm_pos : (0 : ℝ) < (r : ℝ) + m := by
      have hceil : (Nat.ceil |-(r : ℝ)| : ℝ) < m := Nat.cast_lt.mpr (by omega)
      linarith [le_abs_self (-(r : ℝ)), Nat.le_ceil |-(r : ℝ)|]
    have hrm_ne : (r : ℂ) + (m : ℂ) ≠ 0 := fun h0 ↦ hrm_pos.ne' (by simpa using congrArg re h0)
    have hr2_ne : (r : ℂ) + 2 ≠ 0 := fun h0 ↦
      hr 2 (by exact_mod_cast (by push_cast; linear_combination h0 : (r : ℂ) = -(2 : ℕ)))
    have hquad_ne : (r : ℂ) ^ 2 + 2 * (m : ℂ) * (r : ℂ) + 2 * (m : ℂ) ^ 2 - (m : ℂ) ≠ 0 := by
      rw [show (r : ℂ) ^ 2 + 2 * (m : ℂ) * (r : ℂ) + 2 * (m : ℂ) ^ 2 - (m : ℂ) =
        ((((r : ℝ) + m) ^ 2 + (m : ℝ) * (m - 1) : ℝ) : ℂ) by push_cast; ring]
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
      exact_mod_cast (by nlinarith [sq_nonneg ((r : ℝ) + m), sq_pos_of_pos hrm_pos] :
        (0 : ℝ) < ((r : ℝ) + m) ^ 2 + (m : ℝ) * (m - 1)).ne'
    have hsum0 := hiter_f m (by omega)
    rw [show ∑ k ∈ I, A k * ((r : ℂ) + 2) * ((r : ℂ) ^ 2 + 2 * (m : ℂ) * (r : ℂ) +
          2 * (m : ℂ) ^ 2 - (m : ℂ)) * ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k - 3) =
        ((r : ℂ) + 2) * ((r : ℂ) ^ 2 + 2 * (m : ℂ) * (r : ℂ) + 2 * (m : ℂ) ^ 2 - (m : ℂ)) *
          ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k_max - 3).toNat *
          Polynomial.aeval ((r : ℂ) + (m : ℂ)) Q by
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ k_max := Finset.le_sup' id hk
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [show (m : ℤ) - k - 3 = (((m : ℤ) - k_max - 3).toNat : ℤ) + ((k_max - k).toNat : ℤ) by
        omega, zpow_add₀ hrm_ne, zpow_natCast, zpow_natCast]; ring] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left
      (mul_ne_zero (mul_ne_zero hr2_ne hquad_ne) (pow_ne_zero _ hrm_ne))
  have hkc := kolbergization_criterion haddadSharpFertileQuartet I A hA r (fun k _ ↦ hr_dom k)
    hx0 hx_norm hx_alg (fun h0 ↦ hnot_exc ⟨0, 0, by simpa using h0, Or.inl rfl⟩)
    fun n hn hreq ↦ let ⟨c, hc⟩ := mem_monomialExceptionalSet_iff_eq_C_mul_zpow.mp hn
      hnot_exc ⟨n, c, by simpa using hc, Or.inr hreq⟩
  simpa [haddadSharpFertileQuartet, haddadSharpQuartet_K, haddadSharpH_def, haddadSharpTerm_def,
    mul_assoc] using hkc

private lemma norm_poly_eval_nat_le (P : Polynomial ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖P.eval (n : ℂ)‖ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * (n : ℝ) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Finset.sum_mul]
  exact (norm_sum_le P.support _).trans <| Finset.sum_le_sum fun i hi ↦ by
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hn)
        (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi))) (norm_nonneg _)

/-- Absolute summability of the *Théorème dièse* series on `‖x‖ < e⁻¹` for every `a : ℕ`,
polynomial `P : Polynomial ℂ`, and `r : ℚ`. -/
theorem haddad_diesis_summable (a : ℕ) (P : Polynomial ℂ) (r : ℚ) {x : ℂ}
    (hx_norm : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦
      (((r : ℂ) ^ 2 + 2 * (n : ℂ) * (r : ℂ) + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
        ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n) /
      (n.factorial : ℂ) := by
  let r' : ℝ := (‖x‖ + Real.exp (-1)) / 2; have hlt : ‖x‖ < r' := by dsimp [r']; linarith
  have hr'_lt : r' < Real.exp (-1) := by dsimp [r']; linarith
  obtain ⟨C₀, _, hbd⟩ := treeSeries_shift_bound a (P.natDegree + 2)
    (Y := ‖(r : ℂ)‖) (norm_nonneg (r : ℂ)) (norm_nonneg x) hlt
  let Cp : ℝ := ∑ i ∈ P.support, ‖P.coeff i‖
  let C : ℝ := (‖(r : ℂ)‖ ^ 2 + 2 * ‖(r : ℂ)‖ + 3) * Cp * C₀
  refine summable_of_le_treeSeries (C := C) (r' := r') (a + 1)
    ((norm_nonneg x).trans hlt.le) hr'_lt fun m ↦ ?_
  set n := m + (a + 1); have hn1 : 1 ≤ n := by omega
  have hquad := norm_quad_le (w := (r : ℂ)) (Y := ‖(r : ℂ)‖) le_rfl hn1
  have hP_bd := norm_poly_eval_nat_le P hn1; have hbd' := hbd n (by omega) (r : ℂ) le_rfl
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_zpow,
    add_comm (n : ℂ) (r : ℂ)]
  calc _ ≤ ((‖(r : ℂ)‖ ^ 2 + 2 * ‖(r : ℂ)‖ + 3) * (n : ℝ) ^ 2) * ‖(r : ℂ) + (n : ℂ)‖ ^
        ((n : ℤ) - (a : ℤ)) * (Cp * (n : ℝ) ^ P.natDegree) * ‖x‖ ^ n / (n ! : ℝ) := by gcongr
    _ = (‖(r : ℂ)‖ ^ 2 + 2 * ‖(r : ℂ)‖ + 3) * Cp * ((n : ℝ) ^ (P.natDegree + 2) *
          ‖(r : ℂ) + (n : ℂ)‖ ^ ((n : ℤ) - (a : ℤ)) * ‖x‖ ^ n / (n ! : ℝ)) := by
        rw [pow_add]; ring
    _ ≤ C * Real.treeSeriesTerm n r' :=
        (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by dsimp [C]; ring)

/-- **Théorème dièse** (non-singular domain $r \notin -\mathbb{N}$): for every $a : \mathbb{N}$,
nonzero polynomial $P \in \overline{\mathbb{Q}}[z]$, rational $r \ne 0, -1, -2, \dots$, and
nonzero algebraic $x \in \mathbb{C}$ with $\|x\| < e^{-1}$, the sum
$\sum_{n=0}^{\infty} \frac{(r^2 + 2nr + 2n^2 - n)(n+r)^{n-a} P(n)}{n!} x^n$ is
transcendental over $\mathbb{Q}$. -/
theorem haddad_diesis_theorem (a : ℕ) (P : Polynomial ℂ) (hP0 : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) (r : ℚ) (hr : ∀ n : ℕ, r ≠ -(n : ℚ))
    {x : ℂ} (hx0 : x ≠ 0) (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (∑' n : ℕ,
      (((r : ℂ) ^ 2 + 2 * (n : ℂ) * (r : ℂ) + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
        ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n) /
      (n.factorial : ℂ)) := by
  let Q : Polynomial ℂ := P.comp (Polynomial.X - Polynomial.C (r : ℂ))
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := congrArg (·.comp (Polynomial.X + Polynomial.C (r : ℂ))) h0
    simpa [Q, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.comp_X, Polynomial.zero_comp] using hc
  have hQ_alg : ∀ j : ℕ, IsAlgebraic ℚ (Q.coeff j) := fun j ↦ by
    obtain ⟨P₀, hP₀⟩ := toAlgPoly P hP_alg
    let Q₀ : AlgC[X] := P₀.comp (Polynomial.X - Polynomial.C (r : AlgC))
    rw [← show Q₀.map (algebraMap AlgC ℂ) = Q by simp [Q₀, Q, Polynomial.map_comp, hP₀],
      Polynomial.coeff_map]; exact mem_algebraicClosure_iff.mp (Q₀.coeff j).2
  let k_of : ℕ → ℤ := fun j ↦ (a : ℤ) - 3 - (j : ℤ)
  let I : Finset ℤ := (Finset.range (Q.natDegree + 1)).image k_of
  let A : ℤ → ℂ := fun k ↦ Q.coeff ((a : ℤ) - 3 - k).toNat
  have htrans := haddad_sharp_linearComb_transcendental r hr I A (fun _ _ ↦ hQ_alg _)
    ⟨k_of Q.natDegree, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _)),
      by simpa [A, k_of] using Polynomial.leadingCoeff_ne_zero.mpr hQ0⟩ hx0 hx_norm hx_alg
  have hsum_eq : ∑ k ∈ I, A k * x ^ (r : ℂ) * ∑' n : ℕ,
      ((r : ℂ) + 2) * ((r : ℂ) ^ 2 + 2 * (n : ℂ) * (r : ℂ) + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
        ((r : ℂ) + (n : ℂ)) ^ ((n : ℤ) - k - 3) * x ^ n / (n.factorial : ℂ) =
      ((r : ℂ) + 2) * x ^ (r : ℂ) * ∑' n : ℕ,
        (((r : ℂ) ^ 2 + 2 * (n : ℂ) * (r : ℂ) + 2 * (n : ℂ) ^ 2 - (n : ℂ)) *
          ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n) /
        (n.factorial : ℂ) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by dsimp [k_of] at h; omega),
      Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left.symm, ← Summable.tsum_finsetSum
        (fun j _ ↦ (haddad_sharp_linearComb_summable (k_of j) r hx_norm).mul_left _),
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; have hnr : (n : ℂ) + (r : ℂ) ≠ 0 :=
      fun h0 ↦ hr n (by exact_mod_cast (by linear_combination h0 : (r : ℂ) = -(n : ℕ)))
    rw [show P.eval (n : ℂ) = ∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j * ((n : ℂ) + (r : ℂ)) ^ j by rw [← Polynomial.eval_eq_sum_range,
        show Q.eval ((n : ℂ) + (r : ℂ)) = P.eval (n : ℂ) by simp [Q, Polynomial.eval_comp]]]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A (k_of j) = Q.coeff j by dsimp [A, k_of]; congr 1; omega,
      add_comm (r : ℂ) (n : ℂ),
      show (n : ℤ) - k_of j - 3 = ((n : ℤ) - (a : ℤ)) + (j : ℤ) by dsimp [k_of]; omega,
      zpow_add₀ hnr, zpow_natCast]; ring
  rw [hsum_eq] at htrans; exact fun halg ↦ htrans ((((isAlgebraic_algebraMap r).add
    (isAlgebraic_natCast 2)).mul (complex_isAlgebraic_cpow_of_isAlgebraic hx0 hx_alg r)).mul halg)

private def zeroTerm (k : ℤ) (n : ℕ) (x : ℂ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ)
private def zeroS (k : ℤ) (x : ℂ) : ℂ := ∑' n : ℕ, zeroTerm k n x
private lemma zeroS_one (x : ℂ) : zeroS 1 x = treeSeries x := tsum_congr fun n ↦ by
  rcases n with _ | m
  · simp [zeroTerm]
  · rw [zeroTerm, ite_eq_right (Nat.add_one_ne_zero m), treeSeriesTerm_succ,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]; push_cast; ring
private lemma summable_norm_zeroTerm_coeff (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.exp (-1)) : Summable fun n : ℕ ↦
      ‖if n = 0 then (0 : ℂ) else (n : ℂ) ^ ((n : ℤ) - k) / (n.factorial : ℂ)‖ * r ^ n := by
  let r' : ℝ := (r + Real.exp (-1)) / 2; have hlt : r < r' := by dsimp [r']; linarith
  obtain ⟨C₀, _, hbd⟩ := treeSeries_shift_bound k 0 le_rfl hr0 hlt
  exact (summable_nat_add_iff (k.natAbs + 1)).mp (Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) (fun m ↦ by
      simpa [ite_eq_right (by omega : m + (k.natAbs + 1) ≠ 0), norm_div, Complex.norm_natCast,
        norm_zpow, div_mul_eq_mul_div] using hbd (m + (k.natAbs + 1)) (by omega) 0 (by simp))
    (((Real.summable_treeSeriesTerm (by
        rw [abs_of_nonneg (hr0.trans hlt.le)]; dsimp [r']; linarith))
      |>.comp_injective (add_left_injective (k.natAbs + 1))).mul_left C₀))
private lemma summable_zeroTerm (k : ℤ) {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦ zeroTerm k n x :=
  Summable.of_norm ((summable_norm_zeroTerm_coeff k (norm_nonneg x) hx).congr fun n ↦ by
    cases n <;> [simp [zeroTerm]; (simp [zeroTerm, norm_pow]; ring)])
private lemma zeroS_eq_tsum_pow (k : ℤ) : zeroS k = fun z ↦
    ∑' n : ℕ, (if n = 0 then (0 : ℂ) else (n : ℂ) ^ ((n : ℤ) - k) / (n.factorial : ℂ)) * z ^ n :=
  funext fun z ↦ tsum_congr fun n ↦ by cases n <;> [simp [zeroTerm]; (simp [zeroTerm]; ring)]
private lemma analyticOnNhd_zeroS (k : ℤ) :
    AnalyticOnNhd ℂ (zeroS k) (Metric.ball 0 (Real.exp (-1))) :=
  zeroS_eq_tsum_pow k ▸ analyticOnNhd_tsum_of_summable_norm (Real.exp_pos (-1))
    fun r hr0 hr ↦ (summable_norm_zeroTerm_coeff k hr0 hr).congr fun n ↦ by cases n <;> simp
private lemma iteratedDeriv_zeroS (k : ℤ) (n : ℕ) :
    iteratedDeriv n (zeroS k) 0 = if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k) := by
  rw [zeroS_eq_tsum_pow k, iteratedDeriv_tsum_pow_zero (Real.exp_pos (-1))
    fun _ hr0 hr ↦ summable_norm_zeroTerm_coeff k hr0 hr]
  rcases n with _ | m <;> [simp; simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _) : ((m + 1).factorial : ℂ) ≠ 0)]]
private lemma zeroS_ode (k : ℤ) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1))) :
    x * deriv (zeroS (k + 1)) x = zeroS k x := by
  have hb0 := Metric.mem_ball_self (x := (0 : ℂ)) (Real.exp_pos (-1))
  have hf := analyticOnNhd_zeroS (k + 1); have hf0 := hf 0 hb0
  refine sub_eq_zero.mp (analytic_eq_zero_of_iteratedDeriv_zero
    (convex_ball (0 : ℂ) (Real.exp (-1))).isPreconnected hb0 (fun z hz ↦
      ((analyticAt_id : AnalyticAt ℂ (fun w ↦ w) z).fun_mul (hf.deriv z hz)).fun_sub
        (analyticOnNhd_zeroS k z hz)) (fun n ↦ ?_) hx)
  dsimp only [id_eq]; rw [iteratedDeriv_fun_sub (contDiffAt_fun_id.mul hf0.deriv.contDiffAt)
    (analyticOnNhd_zeroS k 0 hb0).contDiffAt, iteratedDeriv_id_mul_zero hf0.deriv,
    iteratedDeriv_zeroS]
  rcases n with _ | m <;> [simp; (
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero m)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← iteratedDeriv_succ',
      iteratedDeriv_zeroS]
    rw [show ((m + 1 : ℕ) : ℤ) - k = 1 + (((m + 1 : ℕ) : ℤ) - (k + 1)) by omega,
      zpow_add₀ hm0, zpow_one, sub_self])]
private def zeroPolyPosStep (P : AlgC[X]) : AlgC[X] :=
  let R := (1 - Polynomial.X) * P.divX
  ∑ j ∈ R.support, Polynomial.C (R.coeff j / ((j + 1 : ℕ) : AlgC)) * Polynomial.X ^ (j + 1)
private def zeroPolyPos : ℕ → AlgC[X]
  | 0 => Polynomial.X | m + 1 => zeroPolyPosStep (zeroPolyPos m)
private lemma zeroPolyPos_coeff_zero : ∀ m : ℕ, (zeroPolyPos m).coeff 0 = 0
  | 0 => by simp [zeroPolyPos]
  | m + 1 => by rw [zeroPolyPos, zeroPolyPosStep, ← Polynomial.lcoeff_apply, map_sum]; simp
private lemma zeroPolyPos_ode (m : ℕ) :
    Polynomial.X * (zeroPolyPos (m + 1)).derivative = (1 - Polynomial.X) * zeroPolyPos m := by
  have hderiv : (zeroPolyPosStep (zeroPolyPos m)).derivative =
      (1 - Polynomial.X) * (zeroPolyPos m).divX := by
    rw [zeroPolyPosStep, Polynomial.derivative_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Polynomial.as_sum_support_C_mul_X_pow ((1 - Polynomial.X) * (zeroPolyPos m).divX)).symm
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, ← mul_assoc, ← Polynomial.C_mul,
      div_mul_cancel₀ _ (by exact_mod_cast Nat.add_one_ne_zero j), Nat.add_sub_cancel]
  rw [zeroPolyPos, hderiv, mul_left_comm]; congr 1
  simpa [zeroPolyPos_coeff_zero m] using Polynomial.X_mul_divX_add (zeroPolyPos m)
private def zeroRNeg : ℕ → AlgC⟮X⟯
  | 0 => RatFunc.X | n + 1 => (RatFunc.X / (1 - RatFunc.X)) * RatFunc.deriv (zeroRNeg n)
private lemma zeroRNeg_prop : ∀ n : ℕ, ∃ d : ℕ, ∃ P : AlgC[X], zeroRNeg n =
    algebraMap AlgC[X] AlgC⟮X⟯ (Polynomial.X * P) /
      algebraMap AlgC[X] AlgC⟮X⟯ ((Polynomial.X - 1) ^ d)
  | 0 => ⟨0, 1, by simp [zeroRNeg, RatFunc.algebraMap_X]⟩
  | n + 1 => by
    obtain ⟨d, P, hR⟩ := zeroRNeg_prop n; let Q : AlgC[X] := (Polynomial.X - 1) ^ d
    refine ⟨2 * d + 1, -(Q * (Polynomial.X * P).derivative - (Polynomial.X * P) * Q.derivative),
      ?_⟩
    rw [zeroRNeg, hR, RatFunc.deriv_div _ Q,
      show (1 - RatFunc.X : AlgC⟮X⟯) = -(RatFunc.X - 1) by ring]
    simp only [Q, map_neg, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X]
    field_simp [show (RatFunc.X - 1 : AlgC⟮X⟯) ≠ 0 from
      fun h ↦ one_sub_ratFunc_X_ne_zero (by linear_combination -h)]; ring
private def zeroR (k : ℤ) : AlgC⟮X⟯ :=
  if 1 ≤ k then algebraMap AlgC[X] AlgC⟮X⟯ (zeroPolyPos (k - 1).toNat) else zeroRNeg (1 - k).toNat
private lemma zeroR_denom_dvd (k : ℤ) : ∃ d : ℕ, (zeroR k).denom ∣ (Polynomial.X - 1) ^ d := by
  rw [zeroR]; split_ifs
  · exact ⟨0, (RatFunc.denom_dvd (one_ne_zero (α := AlgC[X]))).mpr
      ⟨zeroPolyPos (k - 1).toNat, by simp⟩⟩
  · obtain ⟨d, _, hR⟩ := zeroRNeg_prop (1 - k).toNat
    exact ⟨d, denom_dvd_of_div ((Polynomial.monic_X_sub_C (1 : AlgC)).pow d).ne_zero hR⟩
private lemma zeroR_eval_zero (k : ℤ) :
    (zeroR k).denom.eval 0 ≠ 0 ∧ (zeroR k).num.coeff 0 = 0 := by
  rw [zeroR]; split_ifs with hk
  · simp [RatFunc.denom_algebraMap, RatFunc.num_algebraMap, zeroPolyPos_coeff_zero]
  · obtain ⟨d, P, hR⟩ := zeroRNeg_prop (1 - k).toNat
    have hq : (Polynomial.X - 1 : AlgC[X]) ^ d ≠ 0 := ((Polynomial.monic_X_sub_C _).pow d).ne_zero
    have hev0 := congrArg (Polynomial.eval 0) (ratFunc_num_mul_eq (p := Polynomial.X * P) hq)
    rw [← hR] at hev0; simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev0
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · obtain ⟨_, hk⟩ := denom_dvd_of_div hq hR; simpa [h0] using congrArg (Polynomial.eval 0) hk
    · rw [Polynomial.coeff_zero_eq_eval_zero]; exact (mul_eq_zero.mp hev0).resolve_right
        (by simp [pow_ne_zero d (by norm_num : (-1 : AlgC) ≠ 0)])
private lemma zeroR_ode (k : ℤ) :
    RatFunc.X * RatFunc.deriv (zeroR (k + 1)) = (1 - RatFunc.X) * zeroR k := by
  by_cases hk : 1 ≤ k
  · simp only [zeroR, hk, show 1 ≤ k + 1 by omega, ↓reduceIte,
      show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega]
    rw [RatFunc.deriv_algebraMap, ← RatFunc.algebraMap_X, ← map_mul, zeroPolyPos_ode, map_mul,
      map_sub, map_one, RatFunc.algebraMap_X]
  · rcases (by omega : ¬ 1 ≤ k + 1 ∨ k = 0) with hk1 | rfl
    · simp only [zeroR, hk, hk1, ↓reduceIte,
        show (1 - k).toNat = (1 - (k + 1)).toNat + 1 by omega, zeroRNeg]
      field_simp [one_sub_ratFunc_X_ne_zero (K := AlgC)]
    · simp only [zeroR, show ¬ (1 : ℤ) ≤ 0 by omega, show (1 : ℤ) ≤ 0 + 1 by omega, ↓reduceIte,
        show (0 + 1 - 1 : ℤ).toNat = 0 by rfl, show (1 - (0 : ℤ)).toNat = 1 by rfl,
        zeroPolyPos, zeroRNeg, RatFunc.algebraMap_X, RatFunc.deriv_X, mul_one]
      field_simp [one_sub_ratFunc_X_ne_zero (K := AlgC)]
private lemma zeroR_denom_ne_zero_kd (j : ℤ) {z : ℂ} (hz : z ∈ kolbergDomain) :
    Polynomial.aeval z (zeroR j).denom ≠ 0 := by
  refine aeval_ne_zero_of_dvd (zeroR_denom_dvd j).choose_spec ?_
  rw [map_pow, map_sub, Polynomial.aeval_X, map_one]
  exact pow_ne_zero _ fun h0 ↦ Quartet.one_sub_ne_zero_of_kd hz (by linear_combination -h0)
private lemma eval₂_ratFunc_deriv_denom_ne_zero {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {a : L} {g : K⟮X⟯} (hg : Polynomial.eval₂ f a g.denom ≠ 0) :
    Polynomial.eval₂ f a (RatFunc.deriv g).denom ≠ 0 := by
  obtain ⟨_, hk⟩ := denom_dvd_of_div (pow_ne_zero 2 (RatFunc.denom_ne_zero g))
    (RatFunc.deriv_def g)
  exact fun h0 ↦ pow_ne_zero 2 hg (by
    simpa [Polynomial.eval₂_pow, Polynomial.eval₂_mul, h0] using
      congrArg (Polynomial.eval₂ f a) hk)
private lemma zeroS_eq_ratFunc (k : ℤ) {t : ℂ} (ht : t ∈ kolbergDomain) :
    zeroS k (t * Complex.exp (-t)) = RatFunc.eval (algebraMap AlgC ℂ) t (zeroR k) := by
  have hG_an (j : ℤ) : AnalyticOnNhd ℂ (fun z ↦ zeroS j (z * Complex.exp (-z))) kolbergDomain :=
    fun z hz ↦ (analyticOnNhd_zeroS j _ (Quartet.mem_ball_of_kd hz)).comp
      (f := fun w : ℂ ↦ w * Complex.exp (-w)) (by fun_prop)
  have hR_an (j : ℤ) : AnalyticOnNhd ℂ (fun z ↦ RatFunc.eval (algebraMap AlgC ℂ) z (zeroR j))
      kolbergDomain := fun z hz ↦ analyticAt_ratFunc_eval₂ _ _
    (by simpa [Polynomial.aeval_def] using zeroR_denom_ne_zero_kd j hz)
  have hG_ode (j : ℤ) {z : ℂ} (hz : z ∈ kolbergDomain) : (z / (1 - z)) * deriv (fun w ↦
      zeroS (j + 1) (w * Complex.exp (-w))) z = zeroS j (z * Complex.exp (-z)) := by
    have hc := (((analyticOnNhd_zeroS (j + 1) _ (Quartet.mem_ball_of_kd hz)).differentiableAt
      |>.hasDerivAt).comp z ((hasDerivAt_id z).mul (hasDerivAt_id z).neg.cexp)).deriv
    simp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply, id_eq] at hc
    rw [hc, ← zeroS_ode j (Quartet.mem_ball_of_kd hz)]
    field_simp [Quartet.one_sub_ne_zero_of_kd hz]; ring
  have hR_ode (j : ℤ) {z : ℂ} (hz : z ∈ kolbergDomain) : (z / (1 - z)) * deriv (fun w ↦
      RatFunc.eval (algebraMap AlgC ℂ) w (zeroR (j + 1))) z =
      RatFunc.eval (algebraMap AlgC ℂ) z (zeroR j) := by
    have hd1 := zeroR_denom_ne_zero_kd (j + 1) hz; have hd0 := zeroR_denom_ne_zero_kd j hz
    have h1x : (1 - RatFunc.X : AlgC⟮X⟯) = algebraMap AlgC[X] AlgC⟮X⟯ (1 - Polynomial.X) := by
      simp [RatFunc.algebraMap_X]
    have hev := congrArg (RatFunc.eval (algebraMap AlgC ℂ) z) (zeroR_ode j)
    rw [RatFunc.eval_mul _ _ (by simp [RatFunc.denom_X])
        (eval₂_ratFunc_deriv_denom_ne_zero _ (by simpa [Polynomial.aeval_def] using hd1)),
      RatFunc.eval_mul _ _ (by rw [h1x, RatFunc.denom_algebraMap, Polynomial.eval₂_one]; simp)
        (by simpa [Polynomial.aeval_def] using hd0), RatFunc.eval_X,
      show RatFunc.eval (algebraMap AlgC ℂ) z (1 - RatFunc.X : AlgC⟮X⟯) = 1 - z by
        rw [h1x, RatFunc.eval_algebraMap]; simp,
      ← (hasDerivAt_ratFunc_eval_alg (zeroR (j + 1)) hd1).deriv] at hev
    rw [div_mul_eq_mul_div, div_eq_iff (Quartet.one_sub_ne_zero_of_kd hz), mul_comm _ (1 - z),
      ← hev]
  have hbase : ∀ z ∈ kolbergDomain, zeroS 1 (z * Complex.exp (-z)) =
      RatFunc.eval (algebraMap AlgC ℂ) z (zeroR 1) := fun z hz ↦ by
    rw [zeroS_one, treeSeries_mul_exp_neg_eq_self hz]
    simp [zeroR, zeroPolyPos, RatFunc.algebraMap_X, RatFunc.eval_X]
  rcases le_or_gt 1 k with hk | hk
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℤ) + m = k := ⟨(k - 1).toNat, by omega⟩; subst hm; clear hk
    induction m generalizing t with
    | zero => simpa using hbase t ht
    | succ m ih =>
      let k₁ : ℤ := 1 + ((m + 1 : ℕ) : ℤ)
      let D : ℂ → ℂ := fun z ↦
        zeroS k₁ (z * Complex.exp (-z)) - RatFunc.eval (algebraMap AlgC ℂ) z (zeroR k₁)
      have hD_an : AnalyticOnNhd ℂ D kolbergDomain := (hG_an k₁).sub (hR_an k₁)
      refine sub_eq_zero.mp (analytic_eq_zero_of_iteratedDeriv_zero isPreconnected_kolbergDomain
        zero_mem_kolbergDomain hD_an (fun n ↦ ?_) ht)
      rcases n with _ | n
      · simp only [iteratedDeriv_zero, D, zero_mul, sub_eq_zero]
        rw [zeroS, tsum_congr (g := fun _ ↦ (0 : ℂ)) fun n ↦ by cases n <;> simp [zeroTerm],
          tsum_zero]
        simp [RatFunc.eval, Polynomial.eval₂_at_zero, (zeroR_eval_zero _).2]
      · have hev_d : deriv D =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := Filter.eventually_of_mem
            (isOpen_kolbergDomain.mem_nhds zero_mem_kolbergDomain) fun z hz ↦
            continuousAt_eq_of_open_diff_finite isOpen_kolbergDomain hz (Set.finite_singleton 0)
              (hD_an.deriv z hz).continuousAt continuousAt_const fun w ⟨hw_kd, hw0⟩ ↦
                (mul_eq_zero.mp (by
                  rw [deriv_fun_sub (hG_an k₁ w hw_kd).differentiableAt
                      (hR_an k₁ w hw_kd).differentiableAt, mul_sub,
                    ← show (1 : ℤ) + (m : ℤ) + 1 = k₁ by dsimp [k₁]; omega,
                    hG_ode _ hw_kd, hR_ode _ hw_kd, ih hw_kd, sub_self] :
                  (w / (1 - w)) * deriv D w = 0)).resolve_left
                  (div_ne_zero hw0 (Quartet.one_sub_ne_zero_of_kd hw_kd))
        rw [iteratedDeriv_succ', hev_d.iteratedDeriv_eq]; simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℤ) - m = k := ⟨(1 - k).toNat, by omega⟩; subst hm; clear hk
    induction m generalizing t with
    | zero => simpa using hbase t ht
    | succ m ih =>
      rw [← hG_ode (1 - ((m + 1 : ℕ) : ℤ)) ht, ← hR_ode (1 - ((m + 1 : ℕ) : ℤ)) ht,
        show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = 1 - (m : ℤ) by push_cast; omega,
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_kolbergDomain.mem_nhds ht)
          fun w hw ↦ ih hw)]

/-- **Théorème dièse at $r = 0$** (with $n \ge 1$): for every $a : \mathbb{N}$, nonzero polynomial
$P \in \overline{\mathbb{Q}}[z]$, and nonzero algebraic $x \in \mathbb{C}$ with $\|x\| < e^{-1}$,
the series $\sum_{n=1}^{\infty} \frac{(2 n^2 - n) n^{n - a} P(n)}{n!} x^n$ is transcendental
over $\mathbb{Q}$. -/
theorem haddad_diesis_theorem_at_zero (a : ℕ) (P : Polynomial ℂ) (hP0 : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) {x : ℂ} (hx0 : x ≠ 0)
    (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (∑' n : ℕ, if n = 0 then 0 else
      ((2 * (n : ℂ) ^ 2 - (n : ℂ)) * (n : ℂ) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n) /
      (n.factorial : ℂ)) := by
  let RP : Polynomial ℂ := (2 * Polynomial.X ^ 2 - Polynomial.X) * P
  have hRP0 : RP ≠ 0 := mul_ne_zero (fun h0 ↦ by
    simpa [Polynomial.coeff_X] using congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) h0) hP0
  have hRP_alg : ∀ i : ℕ, IsAlgebraic ℚ (RP.coeff i) := fun i ↦ by
    obtain ⟨P₀, hP₀⟩ := toAlgPoly P hP_alg
    let R₀ : AlgC[X] := (2 * Polynomial.X ^ 2 - Polynomial.X) * P₀
    rw [← show R₀.map (algebraMap AlgC ℂ) = RP by simp [R₀, RP, hP₀], Polynomial.coeff_map]
    exact mem_algebraicClosure_iff.mp (R₀.coeff i).2
  let toA := fun (i : ℕ) ↦ (⟨RP.coeff i, mem_algebraicClosure_iff.mpr (hRP_alg i)⟩ : AlgC)
  let t := treeSeries x; have ht_eq := treeSeries_mul_exp_neg hx_norm
  have ht_trans : Transcendental ℚ t :=
    complex_transcendental_of_mul_exp_neg_isAlgebraic (ht_eq.symm ▸ hx0) (ht_eq.symm ▸ hx_alg)
  let g : AlgC⟮X⟯ := ∑ i ∈ (Finset.range (RP.natDegree + 1)).attach,
    RatFunc.C (toA i.1) * zeroR ((a : ℤ) - (i.1 : ℤ))
  let f : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range (RP.natDegree + 1), RP.coeff i * zeroS ((a : ℤ) - (i : ℤ)) z
  have hf_eq (z : ℂ) (hzn : ‖z‖ < Real.exp (-1)) :
      RatFunc.eval (algebraMap AlgC ℂ) (treeSeries z) g = f z := by
    have hw_kd := treeSeries_mem_kolbergDomain hzn; dsimp only [g, f]
    rw [ratFunc_eval_sum_C_mul (algebraMap AlgC ℂ) (Finset.range (RP.natDegree + 1))
      (fun i _ ↦ toA i) (fun i ↦ zeroR ((a : ℤ) - (i : ℤ))) (treeSeries z) fun i _ ↦ by
        simpa [Polynomial.aeval_def] using zeroR_denom_ne_zero_kd _ hw_kd,
      ← Finset.sum_attach (Finset.range (RP.natDegree + 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← zeroS_eq_ratFunc _ hw_kd, treeSeries_mul_exp_neg hzn]; rfl
  have hg0 : g ≠ 0 := fun hg_zero ↦ by
    refine false_of_poly_aeval_shift_zero RP hRP0 0 1 fun j ↦ ?_
    let m := j + 1; have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiter_m : (m : ℂ) ^ ((m : ℤ) - (a : ℤ)) * Polynomial.aeval (m : ℂ) RP = 0 := by
      rw [← show iteratedDeriv m f 0 = (m : ℂ) ^ ((m : ℤ) - (a : ℤ)) *
          Polynomial.aeval (m : ℂ) RP by
        rw [show f = fun z ↦ ∑ i ∈ Finset.range (RP.natDegree + 1), RP.coeff i *
              zeroS ((a : ℤ) - (i : ℤ)) z from rfl,
          iteratedDeriv_sum_const_mul (Finset.range (RP.natDegree + 1)) RP.coeff _ (fun i _ ↦
            analyticOnNhd_zeroS ((a : ℤ) - i) 0 (Metric.mem_ball_self (Real.exp_pos (-1)))) m,
          Polynomial.coe_aeval_eq_eval, Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDeriv_zeroS, ite_eq_right (by omega : m ≠ 0),
          show (m : ℤ) - ((a : ℤ) - (i : ℤ)) = ((m : ℤ) - (a : ℤ)) + (i : ℤ) by omega,
          zpow_add₀ hm0, zpow_natCast]; ring, iteratedDeriv_eq_on_ball (Real.exp_pos (-1))
        (fun z hz ↦ by
          rw [← hf_eq z (by simpa [Metric.mem_ball] using hz), hg_zero, RatFunc.eval_zero])
          m]; simp
    simpa [m, zero_add] using (mul_eq_zero.mp hiter_m).resolve_left (zpow_ne_zero _ hm0)
  have h0E : (0 : ℤ) ∉ monomialExceptionalSet g := fun hmem ↦ by
    obtain ⟨c, hc⟩ := mem_monomialExceptionalSet_iff.mp hmem; rw [zpow_zero, one_mul] at hc
    have hev0 : RatFunc.eval (RingHom.id AlgC) 0 g = 0 := by
      rw [show g = _ from rfl, ratFunc_eval_sum_C_mul (RingHom.id AlgC)
        (Finset.range (RP.natDegree + 1)) (fun i _ ↦ toA i) (fun i ↦ zeroR ((a : ℤ) - (i : ℤ)))
        0 fun i _ ↦ by rw [Polynomial.eval₂_id]; exact (zeroR_eval_zero _).1]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [RatFunc.eval, Polynomial.eval₂_at_zero, (zeroR_eval_zero _).2]
    simp only [hc, RatFunc.eval_C, RingHom.id_apply] at hev0
    exact hg0 (by rw [hc, hev0, map_zero])
  have heval_eq : (∑' n : ℕ, if n = 0 then 0 else
      ((2 * (n : ℂ) ^ 2 - (n : ℂ)) * (n : ℂ) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n) /
      (n.factorial : ℂ)) = t ^ ((0 : ℚ) : ℂ) * RatFunc.eval (algebraMap AlgC ℂ) t g := by
    rw [Rat.cast_zero, Complex.cpow_zero, one_mul, hf_eq x hx_norm]
    dsimp only [f]; simp_rw [zeroS, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ ↦ (summable_zeroTerm _ hx_norm).mul_left _]
    refine tsum_congr fun n ↦ ?_; rcases n with _ | m
    · simp [zeroTerm]
    · have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero m)
      rw [ite_eq_right (Nat.add_one_ne_zero m), show (2 * ((m + 1 : ℕ) : ℂ) ^ 2 -
          ((m + 1 : ℕ) : ℂ)) * ((m + 1 : ℕ) : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (a : ℤ)) *
          P.eval ((m + 1 : ℕ) : ℂ) = RP.eval ((m + 1 : ℕ) : ℂ) *
          ((m + 1 : ℕ) : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (a : ℤ)) by simp [RP]; ring,
        Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zeroTerm, ite_eq_right (Nat.add_one_ne_zero m),
        show ((m + 1 : ℕ) : ℤ) - ((a : ℤ) - (i : ℤ)) =
          ((m + 1 : ℕ) : ℤ) - (a : ℤ) + (i : ℤ) by omega, zpow_add₀ hm0, zpow_natCast]; ring
  rw [heval_eq]; exact complex_transcendental_cpow_mul_eval (r := 0) hg0
    (fun n hn h0 ↦ h0E ((by exact_mod_cast h0.symm : n = 0) ▸ hn)) ht_trans

end LinearCombinationAndDiesis
end
end
end Papers.arxiv_2104_12196
