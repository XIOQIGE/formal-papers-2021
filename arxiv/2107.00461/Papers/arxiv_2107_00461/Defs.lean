module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Core Constants and Continued-Fraction Parameters

This module defines the fundamental constants and continued-fraction sequence functionals used
throughout the formalization of Dmitry Gayfulin, *On the derivative of the Minkowski
question-mark function* (`arXiv:2107.00461`):

- The critical constants `kappa1` ($\kappa_1 = 2 \log \Phi / \log 2$) and `kappa4`
  ($\kappa_4 = \sqrt{(\kappa_1 - 1) / \log 2}$), together with positivity, ordering bounds, and
  the key identity `(\sqrt{2})^{\kappa_1} = \Phi`.
- The partial-quotient prefix `cfPrefix x t`, partial-quotient sum `partialQuotSum x t`, and
  linear deviation functionals `phi1List A` and `phi1 x t` corresponding to $A_t$, $S_x(t)$,
  $\varphi^{(1)}(A)$, and $\varphi^{(1)}_x(t)$.
- The subsequence `gtOneList A` of entries strictly greater than `1` and its length `countGtOne A`
  corresponding to $d_A(1), \ldots, d_A(w(A))$ and $w(A)$.

## Main declarations

- `Papers.«arxiv-2107.00461».kappa1`, `Papers.«arxiv-2107.00461».kappa4`
- `Papers.«arxiv-2107.00461».cfPrefix`, `Papers.«arxiv-2107.00461».partialQuotSum`
- `Papers.«arxiv-2107.00461».phi1List`, `Papers.«arxiv-2107.00461».phi1`
- `Papers.«arxiv-2107.00461».gtOneList`, `Papers.«arxiv-2107.00461».countGtOne`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 1.2
(`\label{Phikappa1}`, `\label{kappa4}`) and Section 3.2 (definition of $w(A_t)$ and $d_{A_t}$).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract

/-! ### Critical Constants $\kappa_1$ and $\kappa_4$ -/

/-- The critical constant $\kappa_1 = \frac{2 \log \Phi}{\log 2}$, where
$\Phi = \frac{1 + \sqrt{5}}{2}$ is the golden ratio. -/
noncomputable def kappa1 : ℝ :=
  2 * Real.log Real.goldenRatio / Real.log 2

/-- Defining equation for `kappa1`. -/
theorem kappa1_def : kappa1 = 2 * Real.log Real.goldenRatio / Real.log 2 := by rfl

/-- The golden ratio satisfies $2 < \Phi^2$. -/
theorem two_lt_goldenRatio_sq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq]
  linarith [Real.one_lt_goldenRatio]

/-- The golden ratio satisfies $\Phi^2 < 4$. -/
theorem goldenRatio_sq_lt_four : Real.goldenRatio ^ 2 < 4 := by
  have h1 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  nlinarith

/-- Strict lower bound `1 < kappa1` (since $\Phi^2 = \Phi + 1 > 2$). -/
theorem one_lt_kappa1 : 1 < kappa1 := by
  rw [kappa1_def, one_lt_div (Real.log_pos (by norm_num))]
  have hlog : Real.log (2 : ℝ) < Real.log (Real.goldenRatio ^ 2) :=
    Real.log_lt_log (by norm_num) two_lt_goldenRatio_sq
  rw [Real.log_pow] at hlog
  simpa using hlog

/-- Strict positivity `0 < kappa1`. -/
theorem kappa1_pos : 0 < kappa1 := zero_lt_one.trans one_lt_kappa1

/-- Strict positivity `0 < kappa1 - 1`. -/
theorem kappa1_sub_one_pos : 0 < kappa1 - 1 := sub_pos.mpr one_lt_kappa1

/-- Strict upper bound `kappa1 < 2` (since $\Phi < 2$). -/
theorem kappa1_lt_two : kappa1 < 2 := by
  rw [kappa1_def, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hlog : Real.log Real.goldenRatio < Real.log 2 :=
    Real.log_lt_log Real.goldenRatio_pos Real.goldenRatio_lt_two
  linarith

/-- Numerical bound `kappa1 < 3 / 2` (since $\Phi^4 = 3 \Phi + 2 < 8$, i.e. $3 \sqrt{5} < 9$). -/
theorem kappa1_lt_three_halves : kappa1 < 3 / 2 := by
  rw [kappa1_def, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hphi_lt : Real.goldenRatio < 17 / 10 := by
    rw [Real.goldenRatio]
    have h5 : Real.sqrt 5 < 12 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpow4 : Real.goldenRatio ^ 4 < 8 := by
    have h4 : Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
    rw [h4, hsq]
    nlinarith [Real.goldenRatio_pos]
  have hlog : Real.log (Real.goldenRatio ^ 4) < Real.log (2 ^ 3 : ℝ) :=
    Real.log_lt_log (pow_pos Real.goldenRatio_pos 4) (by norm_num; exact hpow4)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Exact exponential identity `(\sqrt{2})^{\kappa_1} = \Phi`. -/
@[simp]
theorem sqrt_two_rpow_kappa1 : (Real.sqrt 2) ^ kappa1 = Real.goldenRatio := by
  have hsq_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos hsq_pos, Real.log_sqrt (by norm_num), kappa1_def]
  have hmul : Real.log 2 / 2 * (2 * Real.log Real.goldenRatio / Real.log 2) =
      Real.log Real.goldenRatio := by
    field_simp [hlog2_ne]
  rw [hmul, Real.exp_log Real.goldenRatio_pos]

/-- Multiplicative form `(\sqrt{2})^{\kappa_1 * t} = \Phi^t` for real exponents `t`. -/
theorem sqrt_two_rpow_kappa1_mul (t : ℝ) :
    (Real.sqrt 2) ^ (kappa1 * t) = Real.goldenRatio ^ t := by
  rw [Real.rpow_mul (Real.sqrt_nonneg 2), sqrt_two_rpow_kappa1]

/-- Natural-exponent form `(\sqrt{2})^{\kappa_1 * n} = \Phi^n`. -/
theorem sqrt_two_rpow_kappa1_mul_nat (n : ℕ) :
    (Real.sqrt 2) ^ (kappa1 * (n : ℝ)) = Real.goldenRatio ^ n := by
  rw [sqrt_two_rpow_kappa1_mul, Real.rpow_natCast]

/-- The critical dual constant $\kappa_4 = \sqrt{\frac{\kappa_1 - 1}{\log 2}}$. -/
noncomputable def kappa4 : ℝ :=
  Real.sqrt ((kappa1 - 1) / Real.log 2)

/-- Defining equation for `kappa4`. -/
theorem kappa4_def : kappa4 = Real.sqrt ((kappa1 - 1) / Real.log 2) := by rfl

/-- Strict positivity `0 < kappa4`. -/
theorem kappa4_pos : 0 < kappa4 := by
  rw [kappa4_def]
  exact Real.sqrt_pos.mpr (div_pos kappa1_sub_one_pos (Real.log_pos (by norm_num)))

/-- Square identity `kappa4 ^ 2 = (kappa1 - 1) / Real.log 2`. -/
@[simp]
theorem kappa4_sq : kappa4 ^ 2 = (kappa1 - 1) / Real.log 2 := by
  rw [kappa4_def]
  exact Real.sq_sqrt (div_nonneg kappa1_sub_one_pos.le (Real.log_nonneg (by norm_num)))

/-! ### Continued-Fraction Prefixes, Sums, and $\varphi^{(1)}$ -/

/-- The finite list `A_t = [a_1, ..., a_t]` of the first `t` partial quotients of `x ∈ [0, 1)`. -/
noncomputable def cfPrefix (x : ℝ) (t : ℕ) : List ℕ :=
  (List.range t).map fun i ↦ GenContFract.cfDigit x (i + 1)

/-- Defining equation for `cfPrefix`. -/
theorem cfPrefix_def (x : ℝ) (t : ℕ) :
    cfPrefix x t = (List.range t).map fun i ↦ GenContFract.cfDigit x (i + 1) := by rfl

/-- Length of `cfPrefix x t` is `t`. -/
@[simp]
theorem cfPrefix_length (x : ℝ) (t : ℕ) : (cfPrefix x t).length = t := by
  simp [cfPrefix]

/-- `cfPrefix x 0` is the empty list. -/
@[simp]
theorem cfPrefix_zero (x : ℝ) : cfPrefix x 0 = [] := by
  simp [cfPrefix]

/-- Appending the `(t + 1)`-st partial quotient extends `cfPrefix x t` to `cfPrefix x (t + 1)`. -/
theorem cfPrefix_succ (x : ℝ) (t : ℕ) :
    cfPrefix x (t + 1) = cfPrefix x t ++ [GenContFract.cfDigit x (t + 1)] := by
  simp [cfPrefix, List.range_succ]

/-- The Euler continuant of `cfPrefix x t` equals `cfDenSeq (cfDigit x) t`. -/
theorem continuant_cfPrefix (x : ℝ) (t : ℕ) :
    GenContFract.continuant (cfPrefix x t) = GenContFract.cfDenSeq (GenContFract.cfDigit x) t := by
  rw [cfPrefix_def, ← GenContFract.cfDenSeq_eq_continuant]

/-- Every entry of `cfPrefix x t` is at least `1` when `x ∈ (0, 1)` is irrational. -/
theorem one_le_of_mem_cfPrefix {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x)
    {t a : ℕ} (ha : a ∈ cfPrefix x t) : 1 ≤ a := by
  rw [cfPrefix_def, List.mem_map] at ha
  obtain ⟨i, _, rfl⟩ := ha
  exact (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0, hx1⟩).mp hirr (i + 1) (by omega)

/-- The sum `S_x(t) = a_1 + ... + a_t` of the first `t` partial quotients of `x`. -/
noncomputable def partialQuotSum (x : ℝ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, GenContFract.cfDigit x (i + 1)

/-- Defining equation for `partialQuotSum`. -/
theorem partialQuotSum_def (x : ℝ) (t : ℕ) :
    partialQuotSum x t = ∑ i ∈ Finset.range t, GenContFract.cfDigit x (i + 1) := by rfl

/-- `partialQuotSum x 0 = 0`. -/
@[simp]
theorem partialQuotSum_zero (x : ℝ) : partialQuotSum x 0 = 0 := by
  simp [partialQuotSum]

/-- Recurrence `partialQuotSum x (t + 1) = partialQuotSum x t + cfDigit x (t + 1)`. -/
@[simp]
theorem partialQuotSum_succ (x : ℝ) (t : ℕ) :
    partialQuotSum x (t + 1) = partialQuotSum x t + GenContFract.cfDigit x (t + 1) := by
  simp [partialQuotSum, Finset.sum_range_succ]

/-- `partialQuotSum x t` equals `(cfPrefix x t).sum`. -/
theorem partialQuotSum_eq_sum_cfPrefix (x : ℝ) (t : ℕ) :
    partialQuotSum x t = (cfPrefix x t).sum := by
  induction t with
  | zero => simp
  | succ t ih => simp [cfPrefix_succ, ih]

/-- For irrational `x ∈ [0, 1)`, `t ≤ partialQuotSum x t`. -/
theorem le_partialQuotSum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x) (t : ℕ) :
    t ≤ partialQuotSum x t := by
  have hall := (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0, hx1⟩).mp hirr
  induction t with
  | zero => simp
  | succ t ih =>
    rw [partialQuotSum_succ]
    have h1 := hall (t + 1) (by omega)
    omega

/-- The linear deviation $\varphi^{(1)}(A) = S(A) - \kappa_1 |A|$ of a finite sequence `A`. -/
noncomputable def phi1List (A : List ℕ) : ℝ :=
  (A.sum : ℝ) - kappa1 * (A.length : ℝ)

/-- Defining equation for `phi1List`. -/
theorem phi1List_def (A : List ℕ) :
    phi1List A = (A.sum : ℝ) - kappa1 * (A.length : ℝ) := by rfl

/-- `phi1List [] = 0`. -/
@[simp]
theorem phi1List_nil : phi1List [] = 0 := by
  simp [phi1List]

/-- `phi1List [a] = a - kappa1`. -/
@[simp]
theorem phi1List_singleton (a : ℕ) : phi1List [a] = (a : ℝ) - kappa1 := by
  simp [phi1List]

/-- Additivity of `phi1List` under list concatenation. -/
@[simp]
theorem phi1List_append (A B : List ℕ) :
    phi1List (A ++ B) = phi1List A + phi1List B := by
  simp only [phi1List_def, List.sum_append, List.length_append, Nat.cast_add]
  ring

/-- `phi1List (List.replicate n 1) = (1 - kappa1) * n`. -/
@[simp]
theorem phi1List_replicate_one (n : ℕ) :
    phi1List (List.replicate n 1) = (1 - kappa1) * (n : ℝ) := by
  simp only [phi1List_def, List.sum_replicate, smul_eq_mul, mul_one, List.length_replicate]
  ring

/-- The linear deviation $\varphi^{(1)}_x(t) = S_x(t) - \kappa_1 t$ of the first `t` partial
quotients of `x`. -/
noncomputable def phi1 (x : ℝ) (t : ℕ) : ℝ :=
  (partialQuotSum x t : ℝ) - kappa1 * (t : ℝ)

/-- Defining equation for `phi1`. -/
theorem phi1_def (x : ℝ) (t : ℕ) :
    phi1 x t = (partialQuotSum x t : ℝ) - kappa1 * (t : ℝ) := by rfl

/-- `phi1 x 0 = 0`. -/
@[simp]
theorem phi1_zero (x : ℝ) : phi1 x 0 = 0 := by
  simp [phi1]

/-- `phi1 x t` equals `phi1List (cfPrefix x t)`. -/
theorem phi1_eq_phi1List (x : ℝ) (t : ℕ) :
    phi1 x t = phi1List (cfPrefix x t) := by
  rw [phi1_def, phi1List_def, partialQuotSum_eq_sum_cfPrefix, cfPrefix_length]

/-- Step formula `phi1 x (t + 1) = phi1 x t + cfDigit x (t + 1) - kappa1`. -/
theorem phi1_succ (x : ℝ) (t : ℕ) :
    phi1 x (t + 1) = phi1 x t + (GenContFract.cfDigit x (t + 1) : ℝ) - kappa1 := by
  simp only [phi1_def, partialQuotSum_succ, Nat.cast_add, Nat.cast_one]
  ring

/-! ### Entries Greater Than `1`: `gtOneList` and `countGtOne` -/

/-- The subsequence $d_A(1), \ldots, d_A(w(A))$ of elements of `A` strictly greater than `1`. -/
def gtOneList (A : List ℕ) : List ℕ :=
  A.filter (1 < ·)

/-- Defining equation for `gtOneList`. -/
theorem gtOneList_def (A : List ℕ) : gtOneList A = A.filter (1 < ·) := by rfl

/-- `gtOneList [] = []`. -/
@[simp]
theorem gtOneList_nil : gtOneList [] = [] := by rfl

/-- `gtOneList (A ++ B) = gtOneList A ++ gtOneList B`. -/
@[simp]
theorem gtOneList_append (A B : List ℕ) :
    gtOneList (A ++ B) = gtOneList A ++ gtOneList B := by
  simp [gtOneList]

/-- `gtOneList` on a list of all ones is empty. -/
@[simp]
theorem gtOneList_replicate_one (n : ℕ) : gtOneList (List.replicate n 1) = [] := by
  simp [gtOneList]

/-- Membership in `gtOneList A` means membership in `A` and strictly greater than `1`. -/
@[simp]
theorem mem_gtOneList {A : List ℕ} {d : ℕ} : d ∈ gtOneList A ↔ d ∈ A ∧ 1 < d := by
  simp [gtOneList]

/-- The count $w(A)$ of elements of `A` strictly greater than `1`. -/
def countGtOne (A : List ℕ) : ℕ :=
  (gtOneList A).length

/-- Defining equation for `countGtOne`. -/
theorem countGtOne_def (A : List ℕ) : countGtOne A = (gtOneList A).length := by rfl

/-- `countGtOne [] = 0`. -/
@[simp]
theorem countGtOne_nil : countGtOne [] = 0 := by rfl

/-- `countGtOne (A ++ B) = countGtOne A + countGtOne B`. -/
@[simp]
theorem countGtOne_append (A B : List ℕ) :
    countGtOne (A ++ B) = countGtOne A + countGtOne B := by
  simp [countGtOne]

/-- `countGtOne (List.replicate n 1) = 0`. -/
@[simp]
theorem countGtOne_replicate_one (n : ℕ) : countGtOne (List.replicate n 1) = 0 := by
  simp [countGtOne]

/-- For a list `A` of positive integers (`∀ a ∈ A, 1 ≤ a`), the sum splits into entries `> 1`
plus the remaining ones: `A.sum + countGtOne A = (gtOneList A).sum + A.length`. -/
theorem sum_add_countGtOne {A : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a) :
    A.sum + countGtOne A = (gtOneList A).sum + A.length := by
  induction A with
  | nil => simp
  | cons a rest ih =>
    have ha : 1 ≤ a := hA a List.mem_cons_self
    have hrest : ∀ b ∈ rest, 1 ≤ b := fun b hb ↦ hA b (List.mem_cons_of_mem a hb)
    have ihr := ih hrest
    by_cases h1 : 1 < a
    · have hflt : gtOneList (a :: rest) = a :: gtOneList rest := by
        simp [gtOneList, h1]
      rw [countGtOne_def, hflt]
      rw [countGtOne_def] at ihr
      simp only [List.sum_cons, List.length_cons] at ihr ⊢
      omega
    · have ha1 : a = 1 := by omega
      subst ha1
      have hflt : gtOneList (1 :: rest) = gtOneList rest := by
        simp [gtOneList]
      rw [countGtOne_def, hflt]
      rw [countGtOne_def] at ihr
      simp only [List.sum_cons, List.length_cons] at ihr ⊢
      omega

end Papers.arxiv_2107_00461
