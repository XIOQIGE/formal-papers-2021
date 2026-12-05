module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Gilula,
   "A Class of Simple Rearrangements of the Alternating Harmonic Series", arXiv:2107.01364 (v1),
   https://arxiv.org/abs/2107.01364, Amer. Math. Monthly 125 (2018), no. 3, 245-256,
   doi:10.1080/00029890.2017.1409571. Original paper copyright (c) 2018 Maxim Gilula, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Admissibility, Density, and Non-Vanishing of Involution Rearrangements

This module formalizes the limit expressions, admissibility condition, examples, density in
$\mathbb{R}$, and non-vanishing property for the residue-class involution rearrangements of the
alternating harmonic series studied by Maxim Gilula,
*A Class of Simple Rearrangements of the Alternating Harmonic Series* (`arXiv:2107.01364v1`).

## Main declarations

- `IsAdmissibleQuadruple`, `isAdmissibleQuadruple_iff`,
  `Papers.arxiv_2107_01364.isAdmissibleQuadruple_symm`:
  admissibility condition $b < a$, $d < c$, $\gcd(a, c) \nmid (d - b)$ for positive integers
  $a, b, c, d \in \mathbb{N}^+$.
- `Papers.arxiv_2107_01364.involutionRearrangementShift`,
  `Papers.arxiv_2107_01364.involutionRearrangementShift_def`,
  `Papers.arxiv_2107_01364.involutionRearrangementValue`,
  `Papers.arxiv_2107_01364.involutionRearrangementValue_def`,
  `Papers.arxiv_2107_01364.cyclicRearrangementValue`,
  `Papers.arxiv_2107_01364.cyclicRearrangementValue_def`,
  `Papers.arxiv_2107_01364.cyclicRearrangementValue_two`:
  explicit target limit expressions for involution and order-$m$ cyclic residue rearrangements,
  together with their agreement at $m = 2$.
- `Papers.arxiv_2107_01364.involutionRearrangementValue_odd`,
  `Papers.arxiv_2107_01364.isAdmissibleQuadruple_two_one_four_two`,
  `Papers.arxiv_2107_01364.involutionRearrangementValue_two_one_four_two`:
  invariance at $\log 2$ when $a$ and $c$ are both odd, and evaluation $\log(2)/4$ for the
  introductory example $(a, b, c, d) = (2, 1, 4, 2)$.
- `Papers.arxiv_2107_01364.symmetricLogRatio`, `Papers.arxiv_2107_01364.symmetricLogRatio_def`,
  `Papers.arxiv_2107_01364.symmetricLogRatio_nonneg`,
  `Papers.arxiv_2107_01364.symmetricLogRatio_ne_neg_one`,
  `Papers.arxiv_2107_01364.not_dense_symmetricLogRatio`,
  `Papers.arxiv_2107_01364.closure_range_symmetricLogRatio`:
  analysis of the auxiliary ratio $\frac{\log(n/m)}{m} + \frac{\log(m/n)}{n}$, showing it is
  everywhere nonnegative (hence never $-1$ and not dense in $\mathbb{R}$) with closure
  $[0, \infty)$.
- `Papers.arxiv_2107_01364.isAdmissibleQuadruple_six_mul_add_three_one`,
  `Papers.arxiv_2107_01364.involutionRearrangementShift_six_mul_add_three_one`,
  `Papers.arxiv_2107_01364.isAdmissibleQuadruple_six_mul_add_three_two`,
  `Papers.arxiv_2107_01364.involutionRearrangementShift_six_mul_add_three_two`,
  `Papers.arxiv_2107_01364.dense_involutionRearrangementShift`,
  `Papers.arxiv_2107_01364.dense_involutionRearrangementValue`:
  unconditional density in $\mathbb{R}$ of the shifts and rearrangement values over admissible
  quadruples.
- `Papers.arxiv_2107_01364.involutionRearrangementValue_ne_zero`:
  for all `a, b, c, d : ℕ+`, `involutionRearrangementValue a b c d ≠ 0`.

## Source correspondence

Corresponds to `main.tex`:
- Introduction example (`lines 73, 76–90`):
  `Papers.arxiv_2107_01364.isAdmissibleQuadruple_two_one_four_two`,
  `Papers.arxiv_2107_01364.involutionRearrangementValue_two_one_four_two`.
- Theorem 1 target expression & admissibility (`lines 111–127`):
  `IsAdmissibleQuadruple`, `involutionRearrangementShift`,
  `Papers.arxiv_2107_01364.involutionRearrangementValue`.
- Section 2.2(A) (`lines 207–208`): `Papers.arxiv_2107_01364.involutionRearrangementValue_odd`.
- Section 2.2(B) (`lines 217–222`): `Papers.arxiv_2107_01364.symmetricLogRatio`,
  `Papers.arxiv_2107_01364.isAdmissibleQuadruple_six_mul_add_three_one`,
  `Papers.arxiv_2107_01364.involutionRearrangementShift_six_mul_add_three_one`,
  `Papers.arxiv_2107_01364.isAdmissibleQuadruple_six_mul_add_three_two`,
  `Papers.arxiv_2107_01364.involutionRearrangementShift_six_mul_add_three_two`,
  `Papers.arxiv_2107_01364.dense_involutionRearrangementShift`,
  `Papers.arxiv_2107_01364.dense_involutionRearrangementValue`.
- Section 2.2(C) (`lines 223–225`): `Papers.arxiv_2107_01364.involutionRearrangementValue_ne_zero`.
- Section 2.4 Corollary 2 target expression (`line 345`):
  `Papers.arxiv_2107_01364.cyclicRearrangementValue`,
  `Papers.arxiv_2107_01364.cyclicRearrangementValue_two`.

## Formalization notes

In Section 2.2(B) (`lines 219–220` of `arXiv:2107.01364v1`), the paper writes that proving density
in $\mathbb{R}$ of `involutionRearrangementShift` requires first proving density of
$\frac{\log(n/m)}{m} + \frac{\log(m/n)}{n}$ in $\mathbb{R}$ for $m, n \in \mathbb{N}^+$. In
fact, $\frac{\log(n/m)}{m} + \frac{\log(m/n)}{n} = \frac{(n - m)(\log n - \log m)}{mn} \ge 0$ for
all $m, n \in \mathbb{N}^+$ (`Papers.arxiv_2107_01364.symmetricLogRatio_nonneg`), so this auxiliary
function omits $(-\infty, 0)$ (e.g. never equals $-1$) and has closure $[0, \infty)$ rather than
$\mathbb{R}$ (`Papers.arxiv_2107_01364.not_dense_symmetricLogRatio`,
`Papers.arxiv_2107_01364.closure_range_symmetricLogRatio`). Nevertheless, the main density statement
for admissible involution rearrangements in $\mathbb{R}$ holds unconditionally via the families
$(6m+3, 1, 6n, 2)$ and $(6m+3, 2, 6n, 1)$ directly.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01364

open Filter Topology

section Expressions

/-- Admissibility condition on a quadruple `(a, b, c, d) : ℕ+ × ℕ+ × ℕ+ × ℕ+` for defining an
involution swapping the residue classes `b mod a` and `d mod c`: `b < a`, `d < c`, and
`gcd a c` does not divide `d - b`. -/
def IsAdmissibleQuadruple (a b c d : ℕ+) : Prop :=
  b < a ∧ d < c ∧ ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)

@[simp, grind =]
theorem isAdmissibleQuadruple_iff (a b c d : ℕ+) :
    IsAdmissibleQuadruple a b c d ↔ b < a ∧ d < c ∧ ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b) :=
  Iff.rfl

/-- Symmetry of admissibility under swapping the two residue classes `(a, b)` and `(c, d)`. -/
theorem isAdmissibleQuadruple_symm {a b c d : ℕ+} :
    IsAdmissibleQuadruple c d a b ↔ IsAdmissibleQuadruple a b c d := by
  simp only [isAdmissibleQuadruple_iff, Nat.gcd_comm (c : ℕ) (a : ℕ)]
  have hneg : ((b : ℤ) - d) = -((d : ℤ) - b) := by ring
  rw [hneg, Int.dvd_neg]
  tauto

/-- Explicit logarithmic shift induced by swapping the residue classes `b mod a` and `d mod c`
in the alternating harmonic series. -/
def involutionRearrangementShift (a b c d : ℕ+) : ℝ :=
  Real.log ((c : ℝ) / a) * (((-1 : ℝ) ^ (b : ℕ) + (-1 : ℝ) ^ ((a : ℕ) + b)) / (2 * a)) +
    Real.log ((a : ℝ) / c) * (((-1 : ℝ) ^ (d : ℕ) + (-1 : ℝ) ^ ((c : ℕ) + d)) / (2 * c))

/-- Definitional unfolding lemma for `involutionRearrangementShift`. -/
theorem involutionRearrangementShift_def (a b c d : ℕ+) :
    involutionRearrangementShift a b c d =
      Real.log ((c : ℝ) / a) * (((-1 : ℝ) ^ (b : ℕ) + (-1 : ℝ) ^ ((a : ℕ) + b)) / (2 * a)) +
        Real.log ((a : ℝ) / c) * (((-1 : ℝ) ^ (d : ℕ) + (-1 : ℝ) ^ ((c : ℕ) + d)) / (2 * c)) :=
  rfl

/-- Symmetry of `involutionRearrangementShift` under swapping `(a, b)` and `(c, d)`. -/
theorem involutionRearrangementShift_symm (a b c d : ℕ+) :
    involutionRearrangementShift c d a b = involutionRearrangementShift a b c d := by
  simp only [involutionRearrangementShift_def, add_comm]

/-- Target limit value `Real.log 2 + involutionRearrangementShift a b c d` for the involution
rearrangement of the alternating harmonic series associated with `(a, b, c, d)`. -/
def involutionRearrangementValue (a b c d : ℕ+) : ℝ :=
  Real.log 2 + involutionRearrangementShift a b c d

/-- Definitional unfolding lemma for `involutionRearrangementValue`. -/
theorem involutionRearrangementValue_def (a b c d : ℕ+) :
    involutionRearrangementValue a b c d =
      Real.log 2 + involutionRearrangementShift a b c d :=
  rfl

/-- Symmetry of `involutionRearrangementValue` under swapping `(a, b)` and `(c, d)`. -/
theorem involutionRearrangementValue_symm (a b c d : ℕ+) :
    involutionRearrangementValue c d a b = involutionRearrangementValue a b c d := by
  simp only [involutionRearrangementValue_def, involutionRearrangementShift_symm]

/-- Target limit value for an order-`m` cyclic residue-class rearrangement of the alternating
harmonic series with moduli `a` and residues `b`. -/
def cyclicRearrangementValue {m : ℕ} (a b : Fin m → ℕ+) : ℝ :=
  Real.log 2 + (1 / 2 : ℝ) * ∑ i : Fin m,
    let j : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    Real.log ((a i : ℝ) / a j) *
      (((-1 : ℝ) ^ (b j : ℕ) + (-1 : ℝ) ^ ((a j : ℕ) + b j)) / a j)

/-- Definitional unfolding lemma for `cyclicRearrangementValue`. -/
theorem cyclicRearrangementValue_def {m : ℕ} (a b : Fin m → ℕ+) :
    cyclicRearrangementValue a b =
      Real.log 2 + (1 / 2 : ℝ) * ∑ i : Fin m,
        let j : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        Real.log ((a i : ℝ) / a j) *
          (((-1 : ℝ) ^ (b j : ℕ) + (-1 : ℝ) ^ ((a j : ℕ) + b j)) / a j) :=
  rfl

/-- For `m = 2`, `cyclicRearrangementValue ![a, c] ![b, d]` agrees with
`involutionRearrangementValue a b c d`. -/
theorem cyclicRearrangementValue_two (a b c d : ℕ+) :
    cyclicRearrangementValue ![a, c] ![b, d] = involutionRearrangementValue a b c d := by
  rw [cyclicRearrangementValue_def, involutionRearrangementValue_def,
    involutionRearrangementShift_def, Fin.sum_univ_two]
  have hj0 : ∀ h, (⟨((0 : Fin 2).1 + 1) % 2, h⟩ : Fin 2) = 1 := fun _ ↦ rfl
  have hj1 : ∀ h, (⟨((1 : Fin 2).1 + 1) % 2, h⟩ : Fin 2) = 0 := fun _ ↦ rfl
  dsimp only
  simp only [hj0, hj1, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma neg_one_pow_add_neg_one_pow_add_of_odd {n : ℕ} (k : ℕ) (hn : Odd n) :
    (-1 : ℝ) ^ k + (-1 : ℝ) ^ (n + k) = 0 := by
  rw [pow_add, hn.neg_one_pow]
  ring

private lemma neg_one_pow_add_neg_one_pow_add_of_even {n : ℕ} (k : ℕ) (hn : Even n) :
    (-1 : ℝ) ^ k + (-1 : ℝ) ^ (n + k) = 2 * (-1 : ℝ) ^ k := by
  rw [pow_add, hn.neg_one_pow]
  ring

/-- When both moduli `a` and `c` are odd, the involution rearrangement shift vanishes and the
target limit value equals `Real.log 2`. -/
theorem involutionRearrangementValue_odd {a b c d : ℕ+}
    (ha : Odd (a : ℕ)) (hc : Odd (c : ℕ)) :
    involutionRearrangementValue a b c d = Real.log 2 := by
  rw [involutionRearrangementValue_def, involutionRearrangementShift_def,
    neg_one_pow_add_neg_one_pow_add_of_odd (b : ℕ) ha,
    neg_one_pow_add_neg_one_pow_add_of_odd (d : ℕ) hc]
  ring

/-- The introductory quadruple `(2, 1, 4, 2)` is admissible. -/
theorem isAdmissibleQuadruple_two_one_four_two : IsAdmissibleQuadruple 2 1 4 2 := by
  rw [isAdmissibleQuadruple_iff]
  decide

/-- For the introductory example `(a, b, c, d) = (2, 1, 4, 2)`, the target rearrangement value
equals `Real.log 2 / 4`. -/
theorem involutionRearrangementValue_two_one_four_two :
    involutionRearrangementValue 2 1 4 2 = Real.log 2 / 4 := by
  rw [involutionRearrangementValue_def, involutionRearrangementShift_def]
  have h42 : ((4 : ℕ+) : ℝ) / ((2 : ℕ+) : ℝ) = 2 := by norm_num
  have h24 : ((2 : ℕ+) : ℝ) / ((4 : ℕ+) : ℝ) = 2⁻¹ := by norm_num
  rw [h42, h24, Real.log_inv]
  norm_num [PNat.val_ofNat]
  ring

end Expressions

section AuxiliaryRatio

/-- The auxiliary logarithmic ratio `Real.log (n / m) / m + Real.log (m / n) / n` on `ℕ+`. -/
def symmetricLogRatio (m n : ℕ+) : ℝ :=
  Real.log ((n : ℝ) / m) / m + Real.log ((m : ℝ) / n) / n

/-- Definitional unfolding lemma for `symmetricLogRatio`. -/
theorem symmetricLogRatio_def (m n : ℕ+) :
    symmetricLogRatio m n = Real.log ((n : ℝ) / m) / m + Real.log ((m : ℝ) / n) / n :=
  rfl

/-- For all `m, n : ℕ+`, `0 ≤ symmetricLogRatio m n`. -/
theorem symmetricLogRatio_nonneg (m n : ℕ+) : 0 ≤ symmetricLogRatio m n := by
  rw [symmetricLogRatio_def]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr m.pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  have hlog : Real.log ((m : ℝ) / n) = -Real.log ((n : ℝ) / m) := by
    rw [← Real.log_inv, inv_div]
  have hrewrite :
      Real.log ((n : ℝ) / m) / m + Real.log ((m : ℝ) / n) / n =
        Real.log ((n : ℝ) / m) * (1 / (m : ℝ) - 1 / (n : ℝ)) := by
    rw [hlog]
    ring
  rw [hrewrite]
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · refine mul_nonneg (Real.log_nonneg ?_) (sub_nonneg.mpr ?_)
    · exact (one_le_div hm).mpr hmn
    · exact one_div_le_one_div_of_le hm hmn
  · refine mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos (div_pos hn hm).le ?_)
      (sub_nonpos.mpr ?_)
    · exact (div_le_one hm).mpr hnm
    · exact one_div_le_one_div_of_le hn hnm

/-- `symmetricLogRatio m n` never attains `-1`. -/
theorem symmetricLogRatio_ne_neg_one (m n : ℕ+) : symmetricLogRatio m n ≠ -1 := by
  linarith [symmetricLogRatio_nonneg m n]

/-- The image of `symmetricLogRatio` on `ℕ+ × ℕ+` is not dense in `ℝ`. -/
theorem not_dense_symmetricLogRatio :
    ¬ Dense {x : ℝ | ∃ m n : ℕ+, symmetricLogRatio m n = x} := by
  intro hd
  obtain ⟨x, hxlt, hxS⟩ := hd.inter_open_nonempty (Set.Iio (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩
  rcases hxS with ⟨m, n, rfl⟩
  exact (not_le_of_gt hxlt) (symmetricLogRatio_nonneg m n)

private lemma tendsto_natCast_add_one_atTop :
    Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_natCast_add_one (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / (k + 1 : ℝ)) atTop (nhds 0) := by
  refine ((tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)).congr
    (fun k ↦ ?_)
  simp [Nat.cast_add, Nat.cast_one]

private lemma mem_closure_range_symmetricLogRatio_of_pos {x : ℝ} (hx : 0 < x) :
    x ∈ closure {y : ℝ | ∃ m n : ℕ+, symmetricLogRatio m n = y} := by
  let S : Set ℝ := {y : ℝ | ∃ m n : ℕ+, symmetricLogRatio m n = y}
  let mSeq : ℕ → ℕ+ := fun k ↦ k.succPNat
  let K : ℕ → ℕ := fun k ↦ Nat.ceil (Real.exp (((k + 1 : ℕ) : ℝ) * x))
  have hKpos : ∀ k : ℕ, 0 < K k := fun k ↦ Nat.ceil_pos.mpr (Real.exp_pos _)
  let nSeq : ℕ → ℕ+ := fun k ↦ Nat.toPNat (K k) (hKpos k) * mSeq k
  have hmem : ∀ k : ℕ, symmetricLogRatio (mSeq k) (nSeq k) ∈ S :=
    fun k ↦ ⟨mSeq k, nSeq k, rfl⟩
  have heval : ∀ k : ℕ,
      symmetricLogRatio (mSeq k) (nSeq k) =
        (Real.log (K k : ℝ) / (k + 1 : ℝ)) * (1 - (K k : ℝ)⁻¹) := by
    intro k
    have hm : ((mSeq k : ℕ+) : ℝ) = (k + 1 : ℝ) := by
      dsimp [mSeq]
      rw [Nat.cast_add, Nat.cast_one]
    have hK_ne : (K k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hKpos k).ne'
    have hm_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hn : ((nSeq k : ℕ+) : ℝ) = (K k : ℝ) * (k + 1 : ℝ) := by
      change ((K k * (k + 1) : ℕ) : ℝ) = (K k : ℝ) * (k + 1 : ℝ)
      push_cast
      rfl
    rw [symmetricLogRatio_def, hm, hn]
    have hdiv1 : (K k : ℝ) * (k + 1 : ℝ) / (k + 1 : ℝ) = (K k : ℝ) :=
      mul_div_cancel_right₀ _ hm_ne
    have hdiv2 : (k + 1 : ℝ) / ((K k : ℝ) * (k + 1 : ℝ)) = (K k : ℝ)⁻¹ := by
      rw [mul_comm (K k : ℝ), ← div_div, div_self hm_ne, one_div]
    rw [hdiv1, hdiv2, Real.log_inv]
    field_simp
    ring
  have hK_ge : ∀ k : ℕ, Real.exp ((k + 1 : ℝ) * x) ≤ (K k : ℝ) := by
    intro k
    simpa [K, Nat.cast_add, Nat.cast_one] using
      Nat.le_ceil (Real.exp (((k + 1 : ℕ) : ℝ) * x))
  have hK_le : ∀ k : ℕ, (K k : ℝ) ≤ 2 * Real.exp ((k + 1 : ℝ) * x) := by
    intro k
    have hexp_ge : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * x) :=
      Real.one_le_exp (by positivity)
    have hlt : (K k : ℝ) < Real.exp (((k + 1 : ℕ) : ℝ) * x) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hle : (K k : ℝ) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * x) +
        Real.exp (((k + 1 : ℕ) : ℝ) * x) :=
      hlt.le.trans (add_le_add le_rfl hexp_ge)
    simpa [two_mul, Nat.cast_add, Nat.cast_one] using hle
  have hlog_ge : ∀ k : ℕ, x ≤ Real.log (K k : ℝ) / (k + 1 : ℝ) := by
    intro k
    have h1 : (k + 1 : ℝ) * x ≤ Real.log (K k : ℝ) := by
      rw [← Real.log_exp ((k + 1 : ℝ) * x)]
      exact Real.log_le_log (Real.exp_pos _) (hK_ge k)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr (by linarith)
  have hlog_le : ∀ k : ℕ, Real.log (K k : ℝ) / (k + 1 : ℝ) ≤ x + Real.log 2 / (k + 1 : ℝ) := by
    intro k
    have hK_real_pos : (0 : ℝ) < (K k : ℝ) := Nat.cast_pos.mpr (hKpos k)
    have h1 : Real.log (K k : ℝ) ≤ Real.log 2 + (k + 1 : ℝ) * x := by
      have hmul := Real.log_le_log hK_real_pos (hK_le k)
      rwa [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hmul
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    rw [div_le_iff₀ hk_pos]
    field_simp
    linarith
  have htend_log : Tendsto (fun k : ℕ ↦ Real.log (K k : ℝ) / (k + 1 : ℝ)) atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlog_ge hlog_le
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_add_one (Real.log 2))
  have htend_K : Tendsto (fun k : ℕ ↦ (K k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono hK_ge ?_
    exact Real.tendsto_exp_atTop.comp
      (tendsto_natCast_add_one_atTop.atTop_mul_const hx)
  have htend_fac : Tendsto (fun k : ℕ ↦ 1 - (K k : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp htend_K)
  have htend : Tendsto (fun k : ℕ ↦ symmetricLogRatio (mSeq k) (nSeq k)) atTop (nhds x) := by
    have hprod := htend_log.mul htend_fac
    rw [mul_one] at hprod
    exact hprod.congr (fun k ↦ (heval k).symm)
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- The closure of the image of `symmetricLogRatio` on `ℕ+ × ℕ+` is `[0, ∞)`. -/
theorem closure_range_symmetricLogRatio :
    closure {x : ℝ | ∃ m n : ℕ+, symmetricLogRatio m n = x} = Set.Ici (0 : ℝ) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Ici
    rintro x ⟨m, n, rfl⟩
    exact symmetricLogRatio_nonneg m n
  · rw [← closure_Ioi (0 : ℝ)]
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    exact mem_closure_range_symmetricLogRatio_of_pos hx

end AuxiliaryRatio

section Density

private lemma three_dvd_gcd_six_mul_add_three (m n : ℕ+) :
    3 ∣ Nat.gcd ((6 * m + 3 : ℕ+) : ℕ) ((6 * n : ℕ+) : ℕ) := by
  refine Nat.dvd_gcd ?_ ?_
  · refine ⟨2 * (m : ℕ) + 1, ?_⟩
    simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
    ring
  · refine ⟨2 * (n : ℕ), ?_⟩
    simp only [PNat.mul_coe, PNat.val_ofNat]
    ring

private lemma odd_six_mul_add_three (m : ℕ+) : Odd ((6 * m + 3 : ℕ+) : ℕ) := by
  refine ⟨3 * (m : ℕ) + 1, ?_⟩
  simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]
  ring

private lemma even_six_mul (n : ℕ+) : Even ((6 * n : ℕ+) : ℕ) := by
  refine ⟨3 * (n : ℕ), ?_⟩
  simp only [PNat.mul_coe, PNat.val_ofNat]
  ring

private lemma six_mul_add_three_div_six_mul (m n : ℕ+) :
    ((6 * m + 3 : ℕ+) : ℝ) / ((6 * n : ℕ+) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) / (2 * n) := by
  simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  field_simp
  ring

/-- Every quadruple `(6 * m + 3, 1, 6 * n, 2)` with `m, n : ℕ+` is admissible. -/
theorem isAdmissibleQuadruple_six_mul_add_three_one (m n : ℕ+) :
    IsAdmissibleQuadruple (6 * m + 3) 1 (6 * n) 2 := by
  rw [isAdmissibleQuadruple_iff]
  refine ⟨?_, ?_, ?_⟩
  · change 1 < 6 * (m : ℕ) + 3
    have := m.pos
    omega
  · change 2 < 6 * (n : ℕ)
    have := n.pos
    omega
  · intro hdvd
    change ((Nat.gcd (6 * m + 3 : ℕ+) (6 * n : ℕ+) : ℕ) : ℤ) ∣ 1 at hdvd
    have hg3 := three_dvd_gcd_six_mul_add_three m n
    have hg1 : Nat.gcd ((6 * m + 3 : ℕ+) : ℕ) ((6 * n : ℕ+) : ℕ) = 1 :=
      Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
    rw [hg1] at hg3
    omega

/-- Explicit formula for `involutionRearrangementShift (6 * m + 3) 1 (6 * n) 2`. -/
theorem involutionRearrangementShift_six_mul_add_three_one (m n : ℕ+) :
    involutionRearrangementShift (6 * m + 3) 1 (6 * n) 2 =
      Real.log (((2 * m + 1 : ℕ) : ℝ) / (2 * n)) / (6 * n) := by
  rw [involutionRearrangementShift_def]
  simp only [PNat.val_ofNat]
  rw [neg_one_pow_add_neg_one_pow_add_of_odd 1 (odd_six_mul_add_three m),
    neg_one_pow_add_neg_one_pow_add_of_even 2 (even_six_mul n),
    six_mul_add_three_div_six_mul m n]
  have hc_real : ((6 * n : ℕ+) : ℝ) = 6 * (n : ℝ) := by
    simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  rw [hc_real]
  norm_num
  ring

/-- Every quadruple `(6 * m + 3, 2, 6 * n, 1)` with `m, n : ℕ+` is admissible. -/
theorem isAdmissibleQuadruple_six_mul_add_three_two (m n : ℕ+) :
    IsAdmissibleQuadruple (6 * m + 3) 2 (6 * n) 1 := by
  rw [isAdmissibleQuadruple_iff]
  refine ⟨?_, ?_, ?_⟩
  · change 2 < 6 * (m : ℕ) + 3
    have := m.pos
    omega
  · change 1 < 6 * (n : ℕ)
    have := n.pos
    omega
  · intro hdvd
    change ((Nat.gcd (6 * m + 3 : ℕ+) (6 * n : ℕ+) : ℕ) : ℤ) ∣ -1 at hdvd
    rw [Int.dvd_neg] at hdvd
    have hg3 := three_dvd_gcd_six_mul_add_three m n
    have hg1 : Nat.gcd ((6 * m + 3 : ℕ+) : ℕ) ((6 * n : ℕ+) : ℕ) = 1 :=
      Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
    rw [hg1] at hg3
    omega

/-- Explicit formula for `involutionRearrangementShift (6 * m + 3) 2 (6 * n) 1`. -/
theorem involutionRearrangementShift_six_mul_add_three_two (m n : ℕ+) :
    involutionRearrangementShift (6 * m + 3) 2 (6 * n) 1 =
      -Real.log (((2 * m + 1 : ℕ) : ℝ) / (2 * n)) / (6 * n) := by
  rw [involutionRearrangementShift_def]
  simp only [PNat.val_ofNat]
  rw [neg_one_pow_add_neg_one_pow_add_of_odd 2 (odd_six_mul_add_three m),
    neg_one_pow_add_neg_one_pow_add_of_even 1 (even_six_mul n),
    six_mul_add_three_div_six_mul m n]
  have hc_real : ((6 * n : ℕ+) : ℝ) = 6 * (n : ℝ) := by
    simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  rw [hc_real]
  norm_num
  ring

private lemma tendsto_six_mul_add_three_shift_of_pos {y : ℝ} (hy : 0 < y) :
    ∃ (mSeq nSeq : ℕ → ℕ+),
      Tendsto (fun k ↦ Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * nSeq k)) / (6 * nSeq k))
        atTop (nhds y) := by
  let nSeq : ℕ → ℕ+ := fun k ↦ k.succPNat
  let M : ℕ → ℕ := fun k ↦ Nat.ceil (((k + 1 : ℕ) : ℝ) * Real.exp (6 * ((k + 1 : ℕ) : ℝ) * y))
  have hMpos : ∀ k : ℕ, 0 < M k :=
    fun k ↦ Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.exp_pos _))
  let mSeq : ℕ → ℕ+ := fun k ↦ ⟨M k, hMpos k⟩
  refine ⟨mSeq, nSeq, ?_⟩
  have hexp_ge_one : ∀ k : ℕ, 1 ≤ Real.exp (6 * (k + 1 : ℝ) * y) :=
    fun k ↦ Real.one_le_exp (by positivity)
  have hM_ge : ∀ k : ℕ, (k + 1 : ℝ) * Real.exp (6 * (k + 1 : ℝ) * y) ≤ (M k : ℝ) := by
    intro k
    simpa [M, Nat.cast_add, Nat.cast_one] using
      Nat.le_ceil (((k + 1 : ℕ) : ℝ) * Real.exp (6 * ((k + 1 : ℕ) : ℝ) * y))
  have hM_lt : ∀ k : ℕ, (M k : ℝ) < (k + 1 : ℝ) * Real.exp (6 * (k + 1 : ℝ) * y) + 1 := by
    intro k
    simpa [M, Nat.cast_add, Nat.cast_one] using
      Nat.ceil_lt_add_one (mul_pos (by positivity) (Real.exp_pos _)).le
  have hnum_ge : ∀ k : ℕ,
      Real.exp (6 * (k + 1 : ℝ) * y) ≤
        ((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * (nSeq k : ℝ)) := by
    intro k
    have hn : ((nSeq k : ℕ+) : ℝ) = (k + 1 : ℝ) := by simp [nSeq, Nat.cast_succ]
    have hm : ((mSeq k : ℕ+) : ℝ) = (M k : ℝ) := rfl
    rw [hn, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one, hm]
    have hk_pos : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hk_pos]
    have h1 := hM_ge k
    nlinarith
  have hnum_le : ∀ k : ℕ,
      ((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * (nSeq k : ℝ)) ≤
        3 * Real.exp (6 * (k + 1 : ℝ) * y) := by
    intro k
    have hn : ((nSeq k : ℕ+) : ℝ) = (k + 1 : ℝ) := by simp [nSeq, Nat.cast_succ]
    have hm : ((mSeq k : ℕ+) : ℝ) = (M k : ℝ) := rfl
    rw [hn, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one, hm]
    have hk_pos : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
    rw [div_le_iff₀ hk_pos]
    have h1 := hM_lt k
    have h2 : 1 ≤ (k + 1 : ℝ) * Real.exp (6 * (k + 1 : ℝ) * y) := by
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
      exact one_le_mul_of_one_le_of_one_le hk1 (hexp_ge_one k)
    nlinarith
  have hlow : ∀ k : ℕ,
      y ≤ Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * nSeq k)) / (6 * nSeq k) := by
    intro k
    have hn : ((nSeq k : ℕ+) : ℝ) = (k + 1 : ℝ) := by simp [nSeq, Nat.cast_succ]
    rw [hn, le_div_iff₀ (by positivity)]
    have h1 : 6 * (k + 1 : ℝ) * y ≤ Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * (k + 1 : ℝ))) := by
      rw [← Real.log_exp (6 * (k + 1 : ℝ) * y)]
      refine Real.log_le_log (Real.exp_pos _) ?_
      simpa [hn] using hnum_ge k
    linarith
  have hhigh : ∀ k : ℕ,
      Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * nSeq k)) / (6 * nSeq k) ≤
        y + (Real.log 3 / 6) / (k + 1 : ℝ) := by
    intro k
    have hn : ((nSeq k : ℕ+) : ℝ) = (k + 1 : ℝ) := by simp [nSeq, Nat.cast_succ]
    have hnum_pos : (0 : ℝ) < ((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * (nSeq k : ℝ)) := by positivity
    have h1 : Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * nSeq k)) ≤
        Real.log 3 + 6 * (k + 1 : ℝ) * y := by
      have hmul := Real.log_le_log hnum_pos (hnum_le k)
      rwa [Real.log_mul three_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hmul
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [hn, div_le_iff₀ (by positivity)]
    calc
      Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * (k + 1 : ℝ))) ≤
          Real.log 3 + 6 * (k + 1 : ℝ) * y := by simpa [hn] using h1
      _ = (y + Real.log 3 / 6 / (k + 1 : ℝ)) * (6 * (k + 1 : ℝ)) := by
        field_simp
        ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hhigh
  simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_add_one (Real.log 3 / 6))

/-- The set of involution rearrangement shifts over admissible quadruples is dense in `ℝ`. -/
theorem dense_involutionRearrangementShift :
    Dense {x : ℝ | ∃ a b c d : ℕ+,
      IsAdmissibleQuadruple a b c d ∧ involutionRearrangementShift a b c d = x} := by
  let S : Set ℝ :=
    {x : ℝ | ∃ a b c d : ℕ+,
      IsAdmissibleQuadruple a b c d ∧ involutionRearrangementShift a b c d = x}
  have hpos : ∀ y : ℝ, 0 < y → y ∈ closure S := by
    intro y hy
    obtain ⟨mSeq, nSeq, htend⟩ := tendsto_six_mul_add_three_shift_of_pos hy
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    exact ⟨6 * mSeq k + 3, 1, 6 * nSeq k, 2,
      isAdmissibleQuadruple_six_mul_add_three_one (mSeq k) (nSeq k),
      involutionRearrangementShift_six_mul_add_three_one (mSeq k) (nSeq k)⟩
  have hneg : ∀ y : ℝ, y < 0 → y ∈ closure S := by
    intro y hy
    obtain ⟨mSeq, nSeq, htend⟩ := tendsto_six_mul_add_three_shift_of_pos (neg_pos.mpr hy)
    have htend_neg :
        Tendsto (fun k ↦ -Real.log (((2 * mSeq k + 1 : ℕ) : ℝ) / (2 * nSeq k)) / (6 * nSeq k))
          atTop (nhds y) := by
      simpa [neg_div] using htend.neg
    refine mem_closure_of_tendsto htend_neg (Eventually.of_forall fun k ↦ ?_)
    exact ⟨6 * mSeq k + 3, 2, 6 * nSeq k, 1,
      isAdmissibleQuadruple_six_mul_add_three_two (mSeq k) (nSeq k),
      involutionRearrangementShift_six_mul_add_three_two (mSeq k) (nSeq k)⟩
  have hzero : (0 : ℝ) ∈ closure S := by
    have hIoi : Set.Ioi (0 : ℝ) ⊆ closure S := fun y hy ↦ hpos y hy
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
    rw [← closure_Ioi (0 : ℝ)] at h0
    exact closure_minimal hIoi isClosed_closure h0
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hneg x hx
  · exact hzero
  · exact hpos x hx

/-- The set of involution rearrangement limit values over admissible quadruples is dense in `ℝ`. -/
theorem dense_involutionRearrangementValue :
    Dense {x : ℝ | ∃ a b c d : ℕ+,
      IsAdmissibleQuadruple a b c d ∧ involutionRearrangementValue a b c d = x} := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨y, hy, ⟨a, b, c, d, hadm, rfl⟩⟩ :=
    Metric.dense_iff.mp dense_involutionRearrangementShift (x - Real.log 2) r hr
  refine ⟨involutionRearrangementValue a b c d, ?_, ⟨a, b, c, d, hadm, rfl⟩⟩
  rw [involutionRearrangementValue_def]
  simpa [Real.dist_eq, add_comm, sub_sub] using hy

end Density

section NonVanishing

private lemma dvd_of_two_pow_mul_pow_eq_pow {a c r : ℕ} (ha : 0 < a) (hr : 0 < r)
    (h : 2 ^ (a * c) * a ^ r = c ^ r) : a ∣ c := by
  let g := Nat.gcd a c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha
  let a' := a / g
  let c' := c / g
  have ha' : a' * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have hc' : c' * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
  have hcop : Nat.Coprime a' c' := Nat.coprime_div_gcd_div_gcd hg
  have hmul : 2 ^ (a * c) * a' ^ r * g ^ r = c' ^ r * g ^ r := by
    calc
      2 ^ (a * c) * a' ^ r * g ^ r = 2 ^ (a * c) * (a' * g) ^ r := by rw [mul_pow]; ring
      _ = 2 ^ (a * c) * a ^ r := by rw [ha']
      _ = c ^ r := h
      _ = (c' * g) ^ r := by rw [hc']
      _ = c' ^ r * g ^ r := mul_pow c' g r
  have hcancel : 2 ^ (a * c) * a' ^ r = c' ^ r :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hg r) hmul
  have hdvd : a' ^ r ∣ c' ^ r := ⟨2 ^ (a * c), by rw [← hcancel, mul_comm]⟩
  have hpow_cop : Nat.Coprime (a' ^ r) (c' ^ r) := hcop.pow r r
  have hpow_one : a' ^ r = 1 := Nat.eq_one_of_dvd_one (hpow_cop ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have ha'_one : a' = 1 := by
    rcases Nat.eq_zero_or_pos a' with ha'_zero | ha'_pos
    · rw [ha'_zero, zero_pow hr.ne'] at hpow_one
      exact absurd hpow_one (by decide)
    · by_contra hne
      have hge2 : 2 ≤ a' := by omega
      have hge : 2 ≤ a' ^ r := le_trans (by simpa using Nat.pow_le_pow_right (by omega) hr)
        (Nat.pow_le_pow_left hge2 r)
      omega
  rw [← ha', ha'_one, one_mul]
  exact Nat.gcd_dvd_right a c

private lemma not_two_pow_eq_pow_coprime {k a r : ℕ} (hk : 2 ≤ k) (hr : 0 < r)
    (hcop : Nat.Coprime k r) (h : 2 ^ (k * a) = k ^ r) : False := by
  obtain ⟨m, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hudvd : u ^ r ∣ 2 ^ (k * a) := by
    refine ⟨2 ^ (m * r), ?_⟩
    rw [h, hku, mul_pow, ← pow_mul, mul_comm]
  have hu_pow_odd : Odd (u ^ r) := hu.pow
  have hu_cop : Nat.Coprime (u ^ r) (2 ^ (k * a)) := by
    refine Nat.Coprime.pow_right (k * a) ?_
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (mt even_iff_two_dvd.mpr
      (Nat.not_even_iff_odd.mpr hu_pow_odd)) |>.symm
  have hu_pow_one : u ^ r = 1 := Nat.eq_one_of_dvd_one (hu_cop ▸ Nat.dvd_gcd dvd_rfl hudvd)
  have hu_one : u = 1 := by
    rcases Nat.eq_zero_or_pos u with hu_zero | hu_pos
    · rw [hu_zero, zero_pow hr.ne'] at hu_pow_one
      exact absurd hu_pow_one (by decide)
    · by_contra hne
      have hge2 : 2 ≤ u := by omega
      have hge : 2 ≤ u ^ r := le_trans (by simpa using Nat.pow_le_pow_right (by omega) hr)
        (Nat.pow_le_pow_left hge2 r)
      omega
  have hk2 : k = 2 ^ m := by rw [hku, hu_one, mul_one]
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hk2] at hk
    · exact hm
  have hexp : 2 ^ (2 ^ m * a) = 2 ^ (m * r) := by
    calc
      2 ^ (2 ^ m * a) = 2 ^ (k * a) := by rw [hk2]
      _ = k ^ r := h
      _ = (2 ^ m) ^ r := by rw [hk2]
      _ = 2 ^ (m * r) := by rw [← pow_mul]
  have hmul_eq : 2 ^ m * a = m * r := Nat.pow_right_injective (by norm_num : 1 < 2) hexp
  have hm_dvd : 2 ^ m ∣ m := by
    have hcop2m : Nat.Coprime (2 ^ m) r := hk2 ▸ hcop
    exact hcop2m.dvd_of_dvd_mul_right ⟨a, hmul_eq.symm⟩
  have hle : 2 ^ m ≤ m := Nat.le_of_dvd hm_pos hm_dvd
  exact (not_le_of_gt (Nat.lt_two_pow_self (n := m))) hle

private lemma not_two_pow_mul_pow_eq_pow_sub {a c : ℕ} (ha : 0 < a) (hac : a < c)
    (h : 2 ^ (a * c) * a ^ (c - a) = c ^ (c - a)) : False := by
  have hr : 0 < c - a := Nat.sub_pos_of_lt hac
  obtain ⟨k, hck⟩ := dvd_of_two_pow_mul_pow_eq_pow ha hr h
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp [hck] at hac
    · simp [hck] at hac
    · omega
  have hsub : c - a = (k - 1) * a := by
    rw [Nat.sub_mul, one_mul, hck, mul_comm a k]
  have hcancel : (2 ^ (k * a)) ^ a = (k ^ (k - 1)) ^ a := by
    have hmul :
        (2 ^ (k * a)) ^ a * a ^ ((k - 1) * a) = (k ^ (k - 1)) ^ a * a ^ ((k - 1) * a) := by
      calc
        (2 ^ (k * a)) ^ a * a ^ ((k - 1) * a) = 2 ^ (a * c) * a ^ (c - a) := by
          rw [← pow_mul, ← hsub, show k * a * a = a * (a * k) by ring, ← hck]
        _ = c ^ (c - a) := h
        _ = (k * a) ^ ((k - 1) * a) := by rw [← hsub, hck, mul_comm a k]
        _ = k ^ ((k - 1) * a) * a ^ ((k - 1) * a) := mul_pow k a ((k - 1) * a)
        _ = (k ^ (k - 1)) ^ a * a ^ ((k - 1) * a) := by rw [← pow_mul]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos ha _) hmul
  have heq : 2 ^ (k * a) = k ^ (k - 1) := Nat.pow_left_injective ha.ne' hcancel
  have hcop : Nat.Coprime k (k - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    refine Nat.dvd_one.mp ?_
    have hd1 : Nat.gcd k (k - 1) ∣ k := Nat.gcd_dvd_left k (k - 1)
    have hd2 : Nat.gcd k (k - 1) ∣ k - 1 := Nat.gcd_dvd_right k (k - 1)
    have hsub1 : k - (k - 1) = 1 := by omega
    simpa [hsub1] using Nat.dvd_sub hd1 hd2
  exact not_two_pow_eq_pow_coprime hk2 (by omega) hcop heq

private lemma not_two_pow_mul_pow_eq_pow_add {a c : ℕ} (ha : 0 < a) (hac : a < c)
    (h : 2 ^ (a * c) * a ^ (a + c) = c ^ (a + c)) : False := by
  have hr : 0 < a + c := by omega
  obtain ⟨k, hck⟩ := dvd_of_two_pow_mul_pow_eq_pow ha hr h
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp [hck] at hac
    · simp [hck] at hac
    · omega
  have hadd : a + c = (k + 1) * a := by
    rw [add_mul, one_mul, hck, mul_comm a k, add_comm]
  have hcancel : (2 ^ (k * a)) ^ a = (k ^ (k + 1)) ^ a := by
    have hmul :
        (2 ^ (k * a)) ^ a * a ^ ((k + 1) * a) = (k ^ (k + 1)) ^ a * a ^ ((k + 1) * a) := by
      calc
        (2 ^ (k * a)) ^ a * a ^ ((k + 1) * a) = 2 ^ (a * c) * a ^ (a + c) := by
          rw [← pow_mul, ← hadd, show k * a * a = a * (a * k) by ring, ← hck]
        _ = c ^ (a + c) := h
        _ = (k * a) ^ ((k + 1) * a) := by rw [← hadd, hck, mul_comm a k]
        _ = k ^ ((k + 1) * a) * a ^ ((k + 1) * a) := mul_pow k a ((k + 1) * a)
        _ = (k ^ (k + 1)) ^ a * a ^ ((k + 1) * a) := by rw [← pow_mul]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos ha _) hmul
  have heq : 2 ^ (k * a) = k ^ (k + 1) := Nat.pow_left_injective ha.ne' hcancel
  have hcop : Nat.Coprime k (k + 1) := by simp
  exact not_two_pow_eq_pow_coprime hk2 (by omega) hcop heq

private lemma involutionRearrangementValue_ne_zero_of_even_odd {a b c d : ℕ+}
    (ha : Even (a : ℕ)) (hc : Odd (c : ℕ)) :
    involutionRearrangementValue a b c d ≠ 0 := by
  intro hzero
  rw [involutionRearrangementValue_def, involutionRearrangementShift_def,
    neg_one_pow_add_neg_one_pow_add_of_even (b : ℕ) ha,
    neg_one_pow_add_neg_one_pow_add_of_odd (d : ℕ) hc] at hzero
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr a.pos
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr c.pos
  rcases Nat.even_or_odd (b : ℕ) with hb | hb
  · have hmul : (a : ℝ) * Real.log 2 + Real.log ((c : ℝ) / a) = 0 := by
      have h1 : Real.log 2 + Real.log ((c : ℝ) / a) * ((2 * (-1 : ℝ) ^ (b : ℕ)) / (2 * a)) = 0 := by
        simpa using hzero
      rw [hb.neg_one_pow] at h1
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      calc
        (a : ℝ) * Real.log 2 + Real.log ((c : ℝ) / a) =
            (a : ℝ) * (Real.log 2 + Real.log ((c : ℝ) / a) * (2 * 1 / (2 * a))) := by
          field_simp
        _ = 0 := by rw [h1, mul_zero]
    have hexp : (2 : ℝ) ^ (a : ℕ) * ((c : ℝ) / a) = 1 := by
      have h := congrArg Real.exp hmul
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (div_pos hc_pos ha_pos), Real.exp_zero] at h
      exact h
    have hnat_real : (2 : ℝ) ^ (a : ℕ) * (c : ℝ) = (a : ℝ) := by
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      calc
        (2 : ℝ) ^ (a : ℕ) * (c : ℝ) = ((2 : ℝ) ^ (a : ℕ) * ((c : ℝ) / a)) * a := by field_simp
        _ = 1 * a := by rw [hexp]
        _ = a := one_mul _
    have hnat : 2 ^ (a : ℕ) * (c : ℕ) = (a : ℕ) := by exact_mod_cast hnat_real
    have hlt : (a : ℕ) < 2 ^ (a : ℕ) := Nat.lt_two_pow_self
    have hle : 2 ^ (a : ℕ) ≤ 2 ^ (a : ℕ) * (c : ℕ) := Nat.le_mul_of_pos_right _ c.pos
    omega
  · have hmul : (a : ℝ) * Real.log 2 = Real.log ((c : ℝ) / a) := by
      have h1 : Real.log 2 + Real.log ((c : ℝ) / a) * ((2 * (-1 : ℝ) ^ (b : ℕ)) / (2 * a)) = 0 := by
        simpa using hzero
      rw [hb.neg_one_pow] at h1
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      have h2 : (a : ℝ) * Real.log 2 - Real.log ((c : ℝ) / a) = 0 := by
        calc
          (a : ℝ) * Real.log 2 - Real.log ((c : ℝ) / a) =
              (a : ℝ) * (Real.log 2 + Real.log ((c : ℝ) / a) * (2 * (-1) / (2 * a))) := by
            field_simp
            ring
          _ = 0 := by rw [h1, mul_zero]
      linarith
    have hexp : (2 : ℝ) ^ (a : ℕ) = (c : ℝ) / a := by
      have h := congrArg Real.exp hmul
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (div_pos hc_pos ha_pos)] at h
      exact h
    have hnat_real : (2 : ℝ) ^ (a : ℕ) * (a : ℝ) = (c : ℝ) := by
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      calc
        (2 : ℝ) ^ (a : ℕ) * (a : ℝ) = ((c : ℝ) / a) * a := by rw [hexp]
        _ = c := div_mul_cancel₀ _ ha_ne
    have hnat : 2 ^ (a : ℕ) * (a : ℕ) = (c : ℕ) := by exact_mod_cast hnat_real
    have h2c : Even (c : ℕ) := by
      rw [← hnat]
      exact Even.mul_right (even_iff_two_dvd.mpr (dvd_pow_self 2 a.pos.ne')) (a : ℕ)
    exact (Nat.not_even_iff_odd.mpr hc) h2c

private lemma involutionRearrangementValue_ne_zero_of_even_even_lt {a b c d : ℕ+}
    (ha : Even (a : ℕ)) (hc : Even (c : ℕ)) (hac : a < c) :
    involutionRearrangementValue a b c d ≠ 0 := by
  intro hzero
  rw [involutionRearrangementValue_def, involutionRearrangementShift_def,
    neg_one_pow_add_neg_one_pow_add_of_even (b : ℕ) ha,
    neg_one_pow_add_neg_one_pow_add_of_even (d : ℕ) hc] at hzero
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr a.pos
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr c.pos
  have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
  have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv : Real.log ((a : ℝ) / c) = -Real.log ((c : ℝ) / a) := by
    rw [← Real.log_inv, inv_div]
  rcases Nat.even_or_odd (b : ℕ) with hb | hb <;> rcases Nat.even_or_odd (d : ℕ) with hd | hd
  · have hsum : Real.log 2 + symmetricLogRatio a c = 0 := by
      rw [symmetricLogRatio_def]
      rw [hb.neg_one_pow, hd.neg_one_pow] at hzero
      convert hzero using 1
      ring
    linarith [symmetricLogRatio_nonneg a c]
  · have hpos_ratio : 1 < (c : ℝ) / a := (one_lt_div ha_pos).mpr (Nat.cast_lt.mpr hac)
    have hlog_pos : 0 < Real.log ((c : ℝ) / a) := Real.log_pos hpos_ratio
    rw [hb.neg_one_pow, hd.neg_one_pow, hlog_inv] at hzero
    have hrewrite :
        Real.log 2 + Real.log ((c : ℝ) / a) * (1 / (a : ℝ) + 1 / (c : ℝ)) = 0 := by
      convert hzero using 1
      ring
    have hprod_pos : 0 < Real.log ((c : ℝ) / a) * (1 / (a : ℝ) + 1 / (c : ℝ)) :=
      mul_pos hlog_pos (add_pos (one_div_pos.mpr ha_pos) (one_div_pos.mpr hc_pos))
    linarith
  · rw [hb.neg_one_pow, hd.neg_one_pow, hlog_inv] at hzero
    have heq_log :
        (((a : ℕ) * (c : ℕ) : ℕ) : ℝ) * Real.log 2 =
          (((a : ℕ) + (c : ℕ) : ℕ) : ℝ) * Real.log ((c : ℝ) / a) := by
      have h1 : Real.log 2 - Real.log ((c : ℝ) / a) * (1 / (a : ℝ) + 1 / (c : ℝ)) = 0 := by
        convert hzero using 1
        ring
      have h2 : (a : ℝ) * (c : ℝ) *
          (Real.log 2 - Real.log ((c : ℝ) / a) * (1 / (a : ℝ) + 1 / (c : ℝ))) = 0 := by
        rw [h1, mul_zero]
      push_cast
      have h3 : (a : ℝ) * (c : ℝ) * Real.log 2 =
          ((a : ℝ) + (c : ℝ)) * Real.log ((c : ℝ) / a) := by
        calc
          (a : ℝ) * (c : ℝ) * Real.log 2 =
              (a : ℝ) * (c : ℝ) * (Real.log 2 - Real.log ((c : ℝ) / a) * (1 / a + 1 / c)) +
                ((a : ℝ) + (c : ℝ)) * Real.log ((c : ℝ) / a) := by
            field_simp
            ring
          _ = ((a : ℝ) + (c : ℝ)) * Real.log ((c : ℝ) / a) := by rw [h2, zero_add]
      exact h3
    have hexp : (2 : ℝ) ^ ((a : ℕ) * (c : ℕ)) = ((c : ℝ) / a) ^ ((a : ℕ) + (c : ℕ)) := by
      have h := congrArg Real.exp heq_log
      rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (div_pos hc_pos ha_pos)] at h
      exact h
    have hnat_real :
        (2 : ℝ) ^ ((a : ℕ) * (c : ℕ)) * (a : ℝ) ^ ((a : ℕ) + (c : ℕ)) =
          (c : ℝ) ^ ((a : ℕ) + (c : ℕ)) := by
      calc
        (2 : ℝ) ^ ((a : ℕ) * (c : ℕ)) * (a : ℝ) ^ ((a : ℕ) + (c : ℕ)) =
            ((c : ℝ) / a) ^ ((a : ℕ) + (c : ℕ)) * (a : ℝ) ^ ((a : ℕ) + (c : ℕ)) := by rw [hexp]
        _ = (c : ℝ) ^ ((a : ℕ) + (c : ℕ)) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ha_ne)]
    have hnat : 2 ^ ((a : ℕ) * (c : ℕ)) * (a : ℕ) ^ ((a : ℕ) + (c : ℕ)) =
        (c : ℕ) ^ ((a : ℕ) + (c : ℕ)) := by exact_mod_cast hnat_real
    exact not_two_pow_mul_pow_eq_pow_add a.pos ((PNat.coe_lt_coe a c).mpr hac) hnat
  · rw [hb.neg_one_pow, hd.neg_one_pow, hlog_inv] at hzero
    have hac_nat : (a : ℕ) < (c : ℕ) := (PNat.coe_lt_coe a c).mpr hac
    have heq_log :
        (((a : ℕ) * (c : ℕ) : ℕ) : ℝ) * Real.log 2 =
          (((c : ℕ) - (a : ℕ) : ℕ) : ℝ) * Real.log ((c : ℝ) / a) := by
      have h1 : Real.log 2 - Real.log ((c : ℝ) / a) * (1 / (a : ℝ) - 1 / (c : ℝ)) = 0 := by
        convert hzero using 1
        ring
      have h2 : (a : ℝ) * (c : ℝ) *
          (Real.log 2 - Real.log ((c : ℝ) / a) * (1 / (a : ℝ) - 1 / (c : ℝ))) = 0 := by
        rw [h1, mul_zero]
      rw [Nat.cast_mul, Nat.cast_sub hac_nat.le]
      calc
        (a : ℝ) * (c : ℝ) * Real.log 2 =
            (a : ℝ) * (c : ℝ) * (Real.log 2 - Real.log ((c : ℝ) / a) * (1 / a - 1 / c)) +
              ((c : ℝ) - (a : ℝ)) * Real.log ((c : ℝ) / a) := by
          field_simp
          ring
        _ = ((c : ℝ) - (a : ℝ)) * Real.log ((c : ℝ) / a) := by rw [h2, zero_add]
    have hexp : (2 : ℝ) ^ ((a : ℕ) * (c : ℕ)) = ((c : ℝ) / a) ^ ((c : ℕ) - (a : ℕ)) := by
      have h := congrArg Real.exp heq_log
      rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (div_pos hc_pos ha_pos)] at h
      exact h
    have hnat_real :
        (2 : ℝ) ^ ((a : ℕ) * (c : ℕ)) * (a : ℝ) ^ ((c : ℕ) - (a : ℕ)) =
          (c : ℝ) ^ ((c : ℕ) - (a : ℕ)) := by
      calc
        (2 : ℝ) ^ ((a : ℕ) * (c : ℕ)) * (a : ℝ) ^ ((c : ℕ) - (a : ℕ)) =
            ((c : ℝ) / a) ^ ((c : ℕ) - (a : ℕ)) * (a : ℝ) ^ ((c : ℕ) - (a : ℕ)) := by rw [hexp]
        _ = (c : ℝ) ^ ((c : ℕ) - (a : ℕ)) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ha_ne)]
    have hnat : 2 ^ ((a : ℕ) * (c : ℕ)) * (a : ℕ) ^ ((c : ℕ) - (a : ℕ)) =
        (c : ℕ) ^ ((c : ℕ) - (a : ℕ)) := by exact_mod_cast hnat_real
    exact not_two_pow_mul_pow_eq_pow_sub a.pos hac_nat hnat

/-- For all `a, b, c, d : ℕ+`, the involution rearrangement value
`involutionRearrangementValue a b c d` is nonzero. -/
theorem involutionRearrangementValue_ne_zero (a b c d : ℕ+) :
    involutionRearrangementValue a b c d ≠ 0 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rcases Nat.even_or_odd (a : ℕ) with ha | ha <;> rcases Nat.even_or_odd (c : ℕ) with hc | hc
  · rcases lt_trichotomy a c with hac | rfl | hca
    · exact involutionRearrangementValue_ne_zero_of_even_even_lt ha hc hac
    · rw [involutionRearrangementValue_def, involutionRearrangementShift_def,
        div_self (Nat.cast_ne_zero.mpr a.pos.ne'), Real.log_one]
      simpa using hlog2
    · rw [involutionRearrangementValue_symm]
      exact involutionRearrangementValue_ne_zero_of_even_even_lt hc ha hca
  · exact involutionRearrangementValue_ne_zero_of_even_odd ha hc
  · rw [involutionRearrangementValue_symm]
    exact involutionRearrangementValue_ne_zero_of_even_odd hc ha
  · rw [involutionRearrangementValue_odd ha hc]
    exact hlog2

end NonVanishing

end Papers.arxiv_2107_01364
