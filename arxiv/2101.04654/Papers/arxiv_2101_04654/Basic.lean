module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Data.Nat.Cast.Field

/-!
# Attached Polynomials, Generating Series, and Growth Series

Basic definitions, algebraic recurrence identities, formal power series generating identities, and
complex growth majorant series for the polynomials $P_n^{g,h}(x)$ attached to arithmetic functions
$g, h$ studied by Heim and Neuhauser (`arXiv:2101.04654`).

## Main declarations

* `attachedPoly`: the recursive polynomial sequence $P_n^{g,h}(x)$ attached to
  $g, h : \mathbb{N} \to K$, together with `attachedPoly_def`, `attachedPoly_zero`,
  `attachedPoly_succ`, `attachedPoly_one`, `attachedPoly_one_of_one`, `eval_attachedPoly_succ`,
  `eval_attachedPoly_zero_point`, `map_attachedPoly`, `degree_attachedPoly`,
  `natDegree_attachedPoly`, `leadingCoeff_attachedPoly`, `eval_attachedPoly_sub_div`, and
  `eval_attachedPoly_sub_shift`.
* `idSeq`, `oneSeq`, `pPoly`, `qPoly`: the specializations $P_n^g(x) = P_n^{g,\mathrm{id}}(x)$
  and $Q_n^g(x) = P_n^{g,\mathbf{1}}(x)$.
* `qPoly_generating_series`, `coeff_eq_eval_qPoly_of_mul_eq_one`, `pPoly_generating_series`,
  `coeff_eq_eval_pPoly_of_X_mul_derivative`: formal generating series identities and
  coefficient-uniqueness characterizations.
* `gOneCoeff`, `gOneRadius`, `gOneTerm`, `gOneSeries`, `gTwoCoeff`, `gTwoRadius`, `gTwoTerm`,
  `gTwoSeries`, `kappaA`, `kappaB`: the Section 2 complex growth series $G_1(T)$ and $G_2(T)$,
  their radii of convergence, monotonicity and partial-sum estimates, and the threshold constants
  $\kappa_\varepsilon$.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Eq (`gh`): `attachedPoly`, `attachedPoly_def`, `attachedPoly_zero`, `attachedPoly_succ`,
    `eval_attachedPoly_sub_div`, `eval_attachedPoly_sub_shift`.
  * Eq (`Q`) and Eq (`P`), with $h = \mathbf{1}, \mathrm{id}$: `idSeq`, `oneSeq`, `pPoly`,
    `qPoly`, `qPoly_generating_series`, `coeff_eq_eval_qPoly_of_mul_eq_one`,
    `pPoly_generating_series`, `coeff_eq_eval_pPoly_of_X_mul_derivative`.
  * Section 2 ($G_1$, $G_2$, radii of convergence, and $\kappa_\varepsilon$): `gOneCoeff`,
    `gOneRadius`, `gOneTerm`, `gOneSeries`, `gTwoCoeff`, `gTwoRadius`, `gTwoTerm`, `gTwoSeries`,
    `kappaA`, `kappaB`, `summable_gOneTerm_of_lt_radius`, `summable_gTwoTerm_of_lt_radius`,
    `gOneSeries_mono`, `gTwoSeries_mono`, `norm_mul_le_gOneSeries`,
    `norm_sub_sq_mul_le_gTwoSeries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial

private lemma icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma icc_one_succ_right (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma icc_two_succ_eq_image (n : ℕ) :
    Finset.Icc 2 (n + 1) = (Finset.Icc 1 n).image (· + 1) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro hk
    refine ⟨k - 1, ?_, by omega⟩
    omega
  · rintro ⟨j, hj, rfl⟩
    omega

private lemma ico_one_succ (n : ℕ) :
    Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
  ext k
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

section AttachedPoly

variable {K : Type*} [Field K]

/-- Polynomials $P_n^{g,h}(x)$ attached to sequences `g, h : ℕ → K`, defined recursively by
$P_0^{g,h}(x) = 1$ and $P_n^{g,h}(x) = \frac{x}{h(n)} \sum_{k=1}^{n} g(k) P_{n-k}^{g,h}(x)$ for
$n \ge 1$. -/
noncomputable def attachedPoly (g h : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | n + 1 =>
    C (h (n + 1))⁻¹ * X *
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach, C (g k.1) * attachedPoly g h (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk := Finset.mem_Icc.mp k.2
  omega

/-- The degree-`0` attached polynomial `attachedPoly g h 0` is `1`. -/
@[simp, grind =]
theorem attachedPoly_zero (g h : ℕ → K) : attachedPoly g h 0 = 1 := by
  rw [attachedPoly]

/-- Recursive formula for `attachedPoly g h (n + 1)`. -/
theorem attachedPoly_succ (g h : ℕ → K) (n : ℕ) :
    attachedPoly g h (n + 1) =
      C (h (n + 1))⁻¹ * X *
        ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * attachedPoly g h (n + 1 - k) := by
  rw [attachedPoly]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦ C (g k) * attachedPoly g h (n + 1 - k)

/-- Unified defining formula for `attachedPoly g h n`. -/
theorem attachedPoly_def (g h : ℕ → K) (n : ℕ) :
    attachedPoly g h n =
      if n = 0 then 1
      else C (h n)⁻¹ * X * ∑ k ∈ Finset.Icc 1 n, C (g k) * attachedPoly g h (n - k) := by
  cases n with
  | zero => simp
  | succ n => simp [attachedPoly_succ]

/-- Explicit formula for `attachedPoly g h 1`. -/
theorem attachedPoly_one (g h : ℕ → K) :
    attachedPoly g h 1 = C (g 1 / h 1) * X := by
  rw [attachedPoly_succ, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, attachedPoly_zero,
    mul_one, mul_right_comm, ← C_mul, inv_mul_eq_div]

/-- Explicit formula for `attachedPoly g h 1` when `g 1 = 1`. -/
theorem attachedPoly_one_of_one {g h : ℕ → K} (hg : g 1 = 1) :
    attachedPoly g h 1 = C (h 1)⁻¹ * X := by
  rw [attachedPoly_one, hg, one_div]

/-- Evaluation recursion for `(attachedPoly g h (n + 1)).eval x`. -/
theorem eval_attachedPoly_succ (g h : ℕ → K) (n : ℕ) (x : K) :
    (attachedPoly g h (n + 1)).eval x =
      (x / h (n + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), g k * (attachedPoly g h (n + 1 - k)).eval x := by
  rw [attachedPoly_succ]
  simp only [eval_mul, eval_C, eval_X, eval_finsetSum]
  rw [div_eq_mul_inv, mul_comm x (h (n + 1))⁻¹]

/-- For `1 ≤ n`, `attachedPoly g h n` vanishes at `0`. -/
@[simp]
theorem eval_attachedPoly_zero_point (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (attachedPoly g h n).eval 0 = 0 := by
  cases n with
  | zero => simp at hn
  | succ m => rw [eval_attachedPoly_succ, zero_div, zero_mul]

/-- Functoriality of `attachedPoly` under field homomorphisms. -/
theorem map_attachedPoly {L : Type*} [Field L] (φ : K →+* L) (g h : ℕ → K) (n : ℕ) :
    (attachedPoly g h n).map φ = attachedPoly (φ ∘ g) (φ ∘ h) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [attachedPoly_succ, attachedPoly_succ, Polynomial.map_mul, Polynomial.map_mul,
        map_C, map_X, Polynomial.map_sum, map_inv₀]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      rw [Polynomial.map_mul, map_C, Function.comp_apply, ih (m + 1 - k) (by omega)]

private lemma attachedPoly_degree_and_leadingCoeff {g h : ℕ → K} (hg : g 1 = 1) :
    ∀ n : ℕ, (∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) →
      (attachedPoly g h n).degree = n ∧
        (attachedPoly g h n).leadingCoeff = (∏ k ∈ Finset.Icc 1 n, h k)⁻¹
  | 0, _ => by simp
  | m + 1, hh => by
    have ihm : ∀ j ≤ m, (attachedPoly g h j).degree = j ∧
        (attachedPoly g h j).leadingCoeff = (∏ k ∈ Finset.Icc 1 j, h k)⁻¹ :=
      fun j hj ↦ attachedPoly_degree_and_leadingCoeff hg j fun k hk1 hkj ↦
        hh k hk1 (hkj.trans (Nat.le_succ_of_le hj))
    have hdeg_m : (attachedPoly g h m).degree = m := (ihm m le_rfl).1
    have hlc_m : (attachedPoly g h m).leadingCoeff = (∏ k ∈ Finset.Icc 1 m, h k)⁻¹ :=
      (ihm m le_rfl).2
    let S : K[X] := ∑ k ∈ Finset.Icc 1 (m + 1), C (g k) * attachedPoly g h (m + 1 - k)
    let R : K[X] := ∑ k ∈ Finset.Icc 2 (m + 1), C (g k) * attachedPoly g h (m + 1 - k)
    have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 (m + 1) := by simp [Finset.mem_Icc]
    have hS_eq : S = attachedPoly g h m + R := by
      dsimp [S, R]
      rw [icc_one_succ, Finset.sum_insert h1_not_mem, Nat.add_sub_cancel, hg, map_one, one_mul]
    have hR_deg : R.degree < (attachedPoly g h m).degree := by
      rw [hdeg_m]
      refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by simp))).mpr fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk_le : m + 1 - k < m := by omega
      have hdeg_j : (attachedPoly g h (m + 1 - k)).degree = ↑(m + 1 - k) :=
        (ihm (m + 1 - k) hk_le.le).1
      refine (degree_mul_le _ _).trans_lt ?_
      have hC_le : (C (g k)).degree ≤ 0 := degree_C_le
      calc
        (C (g k)).degree + (attachedPoly g h (m + 1 - k)).degree
            ≤ 0 + ↑(m + 1 - k) := add_le_add hC_le hdeg_j.le
        _ = ↑(m + 1 - k) := zero_add _
        _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk_le
    have hS_deg : S.degree = m := by
      rw [hS_eq, degree_add_eq_left_of_degree_lt hR_deg, hdeg_m]
    have hS_lc : S.leadingCoeff = (∏ k ∈ Finset.Icc 1 m, h k)⁻¹ := by
      rw [hS_eq, add_comm, leadingCoeff_add_of_degree_lt hR_deg, hlc_m]
    have hh_succ : h (m + 1) ≠ 0 := hh (m + 1) (by omega) le_rfl
    have hinv_ne : (h (m + 1))⁻¹ ≠ 0 := inv_ne_zero hh_succ
    have hL_deg : (C (h (m + 1))⁻¹ * X).degree = 1 := degree_C_mul_X hinv_ne
    have hL_lc : (C (h (m + 1))⁻¹ * X).leadingCoeff = (h (m + 1))⁻¹ := by
      rw [leadingCoeff_mul_X, leadingCoeff_C]
    have h_eq : attachedPoly g h (m + 1) = (C (h (m + 1))⁻¹ * X) * S := attachedPoly_succ g h m
    refine ⟨?_, ?_⟩
    · rw [h_eq, degree_mul, hL_deg, hS_deg]
      norm_cast
      omega
    · rw [h_eq, leadingCoeff_mul, hL_lc, hS_lc, icc_one_succ_right,
        Finset.prod_insert (by simp [Finset.mem_Icc]), mul_inv]

/-- When `g 1 = 1` and `h k ≠ 0` for `1 ≤ k ≤ n`, `attachedPoly g h n` has degree `n`. -/
theorem degree_attachedPoly {g h : ℕ → K} {n : ℕ} (hg : g 1 = 1)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (attachedPoly g h n).degree = n :=
  (attachedPoly_degree_and_leadingCoeff hg n hh).1

/-- When `g 1 = 1` and `h k ≠ 0` for `1 ≤ k ≤ n`, `attachedPoly g h n` has `natDegree` equal
to `n`. -/
theorem natDegree_attachedPoly {g h : ℕ → K} {n : ℕ} (hg : g 1 = 1)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (attachedPoly g h n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_attachedPoly hg hh)

/-- When `g 1 = 1` and `h k ≠ 0` for `1 ≤ k ≤ n`, the leading coefficient of `attachedPoly g h n`
is `(∏ k ∈ Finset.Icc 1 n, h k)⁻¹`. -/
theorem leadingCoeff_attachedPoly {g h : ℕ → K} {n : ℕ} (hg : g 1 = 1)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (attachedPoly g h n).leadingCoeff = (∏ k ∈ Finset.Icc 1 n, h k)⁻¹ :=
  (attachedPoly_degree_and_leadingCoeff hg n hh).2

/-- Difference identity isolating the leading term `(x / h (n + 1)) * (attachedPoly g h n).eval x`
when `g 1 = 1`. -/
theorem eval_attachedPoly_sub_div {g h : ℕ → K} (hg : g 1 = 1) (n : ℕ) (x : K) :
    (attachedPoly g h (n + 1)).eval x - (x / h (n + 1)) * (attachedPoly g h n).eval x =
      (x / h (n + 1)) * ∑ k ∈ Finset.Icc 1 n, g (k + 1) * (attachedPoly g h (n - k)).eval x := by
  rw [eval_attachedPoly_succ, icc_one_succ, Finset.sum_insert (by simp [Finset.mem_Icc]),
    Nat.add_sub_cancel, hg, one_mul, icc_two_succ_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  have hsub :
      ∑ k ∈ Finset.Icc 1 n, g (k + 1) * (attachedPoly g h (n + 1 - (k + 1))).eval x =
        ∑ k ∈ Finset.Icc 1 n, g (k + 1) * (attachedPoly g h (n - k)).eval x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_add_right]
  rw [hsub]
  ring

/-- Shifted difference identity isolating `((x + g 2 * h n) / h (n + 1)) * ...` for `1 ≤ n`,
`g 1 = 1`, and `h n ≠ 0`. -/
theorem eval_attachedPoly_sub_shift {g h : ℕ → K} {n : ℕ} (hn : 1 ≤ n) (hg : g 1 = 1)
    (hh : h n ≠ 0) (x : K) :
    (attachedPoly g h (n + 1)).eval x -
        ((x + g 2 * h n) / h (n + 1)) * (attachedPoly g h n).eval x =
      (x / h (n + 1)) *
        ∑ k ∈ Finset.Icc 2 n, (g (k + 1) - g 2 * g k) * (attachedPoly g h (n - k)).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdiv := eval_attachedPoly_sub_div (h := h) hg (m + 1) x
  have hsplit :
      ∑ k ∈ Finset.Icc 1 (m + 1), g (k + 1) * (attachedPoly g h (m + 1 - k)).eval x =
        g 2 * (attachedPoly g h m).eval x +
          ∑ k ∈ Finset.Icc 2 (m + 1), g (k + 1) * (attachedPoly g h (m + 1 - k)).eval x := by
    rw [icc_one_succ, Finset.sum_insert (by simp [Finset.mem_Icc]), Nat.add_sub_cancel]
  have heval_m1 :
      h (m + 1) * (attachedPoly g h (m + 1)).eval x =
        x * (attachedPoly g h m).eval x +
          x * ∑ k ∈ Finset.Icc 2 (m + 1), g k * (attachedPoly g h (m + 1 - k)).eval x := by
    have hs := eval_attachedPoly_succ g h m x
    rw [icc_one_succ, Finset.sum_insert (by simp [Finset.mem_Icc]), Nat.add_sub_cancel, hg,
      one_mul] at hs
    have hmul := congrArg (h (m + 1) * ·) hs
    rw [← mul_assoc, mul_div_cancel₀ _ hh] at hmul
    rw [hmul]
    ring
  have hxm :
      x * (attachedPoly g h m).eval x =
        h (m + 1) * (attachedPoly g h (m + 1)).eval x -
          x * ∑ k ∈ Finset.Icc 2 (m + 1), g k * (attachedPoly g h (m + 1 - k)).eval x :=
    eq_sub_of_add_eq heval_m1.symm
  have hsum_sub :
      ∑ k ∈ Finset.Icc 2 (m + 1),
          (g (k + 1) - g 2 * g k) * (attachedPoly g h (m + 1 - k)).eval x =
        ∑ k ∈ Finset.Icc 2 (m + 1), g (k + 1) * (attachedPoly g h (m + 1 - k)).eval x -
          g 2 * ∑ k ∈ Finset.Icc 2 (m + 1), g k * (attachedPoly g h (m + 1 - k)).eval x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_sub]
  calc
    (attachedPoly g h (m + 1 + 1)).eval x -
        ((x + g 2 * h (m + 1)) / h (m + 1 + 1)) * (attachedPoly g h (m + 1)).eval x
      = ((attachedPoly g h (m + 1 + 1)).eval x -
          (x / h (m + 1 + 1)) * (attachedPoly g h (m + 1)).eval x) -
          (g 2 / h (m + 1 + 1)) * (h (m + 1) * (attachedPoly g h (m + 1)).eval x) := by ring
    _ = (x / h (m + 1 + 1)) *
          (g 2 * (attachedPoly g h m).eval x +
            ∑ k ∈ Finset.Icc 2 (m + 1), g (k + 1) * (attachedPoly g h (m + 1 - k)).eval x) -
          (g 2 / h (m + 1 + 1)) * (h (m + 1) * (attachedPoly g h (m + 1)).eval x) := by
        rw [hdiv, hsplit]
    _ = (g 2 / h (m + 1 + 1)) * (x * (attachedPoly g h m).eval x) +
          (x / h (m + 1 + 1)) *
            ∑ k ∈ Finset.Icc 2 (m + 1), g (k + 1) * (attachedPoly g h (m + 1 - k)).eval x -
          (g 2 / h (m + 1 + 1)) * (h (m + 1) * (attachedPoly g h (m + 1)).eval x) := by ring
    _ = (x / h (m + 1 + 1)) *
          (∑ k ∈ Finset.Icc 2 (m + 1), g (k + 1) * (attachedPoly g h (m + 1 - k)).eval x -
            g 2 * ∑ k ∈ Finset.Icc 2 (m + 1), g k * (attachedPoly g h (m + 1 - k)).eval x) := by
        rw [hxm]
        ring

end AttachedPoly

section SpecialCases

/-- The identity arithmetic sequence `n ↦ (n : K)`. -/
def idSeq (K : Type*) [Semiring K] : ℕ → K :=
  Nat.cast

/-- Definitional simplification for `idSeq`. -/
@[simp]
theorem idSeq_apply (K : Type*) [Semiring K] (n : ℕ) : idSeq K n = n := by
  rfl

/-- The constant-`1` arithmetic sequence extended by `0` at `0`: `n ↦ if n = 0 then 0 else 1`. -/
def oneSeq (K : Type*) [Semiring K] (n : ℕ) : K :=
  if n = 0 then 0 else 1

/-- Definitional expansion of `oneSeq`. -/
theorem oneSeq_def (K : Type*) [Semiring K] (n : ℕ) :
    oneSeq K n = if n = 0 then 0 else 1 := by
  rfl

/-- Value of `oneSeq` at `0`. -/
@[simp]
theorem oneSeq_zero (K : Type*) [Semiring K] : oneSeq K 0 = 0 := by
  rfl

/-- Value of `oneSeq` at `n + 1`. -/
@[simp]
theorem oneSeq_succ (K : Type*) [Semiring K] (n : ℕ) : oneSeq K (n + 1) = 1 := by
  rfl

variable {K : Type*} [Field K]

/-- The polynomials $P_n^g(x) := P_n^{g,\mathrm{id}}(x)$ attached to `g` and `idSeq K`. -/
noncomputable def pPoly (g : ℕ → K) : ℕ → K[X] :=
  attachedPoly g (idSeq K)

/-- The polynomials $Q_n^g(x) := P_n^{g,\mathbf{1}}(x)$ attached to `g` and `oneSeq K`. -/
noncomputable def qPoly (g : ℕ → K) : ℕ → K[X] :=
  attachedPoly g (oneSeq K)

/-- Definitional identity for `pPoly`. -/
theorem pPoly_def (g : ℕ → K) : pPoly g = attachedPoly g (idSeq K) := by
  rfl

/-- Definitional identity for `qPoly`. -/
theorem qPoly_def (g : ℕ → K) : qPoly g = attachedPoly g (oneSeq K) := by
  rfl

/-- The degree-`0` polynomial `pPoly g 0` is `1`. -/
@[simp, grind =]
theorem pPoly_zero (g : ℕ → K) : pPoly g 0 = 1 := by
  rw [pPoly_def, attachedPoly_zero]

/-- The degree-`0` polynomial `qPoly g 0` is `1`. -/
@[simp, grind =]
theorem qPoly_zero (g : ℕ → K) : qPoly g 0 = 1 := by
  rw [qPoly_def, attachedPoly_zero]

/-- Recursive formula for `pPoly g (n + 1)`. -/
theorem pPoly_succ (g : ℕ → K) (n : ℕ) :
    pPoly g (n + 1) =
      C ((n + 1 : K))⁻¹ * X * ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * pPoly g (n + 1 - k) := by
  simpa [pPoly_def] using attachedPoly_succ g (idSeq K) n

/-- Recursive formula for `qPoly g (n + 1)`. -/
theorem qPoly_succ (g : ℕ → K) (n : ℕ) :
    qPoly g (n + 1) = X * ∑ k ∈ Finset.Icc 1 (n + 1), C (g k) * qPoly g (n + 1 - k) := by
  simpa [qPoly_def] using attachedPoly_succ g (oneSeq K) n

/-- Evaluation formula for `pPoly g n`. -/
theorem eval_pPoly (g : ℕ → K) (n : ℕ) (x : K) :
    (pPoly g n).eval x =
      if n = 0 then 1
      else (x / n) * ∑ k ∈ Finset.Icc 1 n, g k * (pPoly g (n - k)).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    simpa [pPoly_def] using eval_attachedPoly_succ g (idSeq K) m x

/-- Evaluation recursion for `pPoly g (n + 1)`. -/
theorem eval_pPoly_succ (g : ℕ → K) (n : ℕ) (x : K) :
    (pPoly g (n + 1)).eval x =
      (x / (n + 1 : K)) * ∑ k ∈ Finset.Icc 1 (n + 1), g k * (pPoly g (n + 1 - k)).eval x := by
  simpa [pPoly_def] using eval_attachedPoly_succ g (idSeq K) n x

/-- Evaluation formula for `qPoly g n`. -/
theorem eval_qPoly (g : ℕ → K) (n : ℕ) (x : K) :
    (qPoly g n).eval x =
      if n = 0 then 1
      else x * ∑ k ∈ Finset.Icc 1 n, g k * (qPoly g (n - k)).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    simpa [qPoly_def] using eval_attachedPoly_succ g (oneSeq K) m x

/-- Evaluation recursion for `qPoly g (n + 1)`. -/
theorem eval_qPoly_succ (g : ℕ → K) (n : ℕ) (x : K) :
    (qPoly g (n + 1)).eval x =
      x * ∑ k ∈ Finset.Icc 1 (n + 1), g k * (qPoly g (n + 1 - k)).eval x := by
  simpa [qPoly_def] using eval_attachedPoly_succ g (oneSeq K) n x

/-- Functoriality of `pPoly` under field homomorphisms. -/
theorem map_pPoly {L : Type*} [Field L] (φ : K →+* L) (g : ℕ → K) (n : ℕ) :
    (pPoly g n).map φ = pPoly (φ ∘ g) n := by
  rw [pPoly_def, pPoly_def, map_attachedPoly]
  have hcomp : φ ∘ idSeq K = idSeq L := by
    ext k
    simp
  rw [hcomp]

/-- Functoriality of `qPoly` under field homomorphisms. -/
theorem map_qPoly {L : Type*} [Field L] (φ : K →+* L) (g : ℕ → K) (n : ℕ) :
    (qPoly g n).map φ = qPoly (φ ∘ g) n := by
  rw [qPoly_def, qPoly_def, map_attachedPoly]
  have hcomp : φ ∘ oneSeq K = oneSeq L := by
    ext k
    cases k <;> simp
  rw [hcomp]

end SpecialCases

section GeneratingSeries

/-- Generating series identity for `qPoly`:
$(\sum_{n=0}^\infty Q_n^g(z) q^n)(1 - z \sum_{n=1}^\infty g(n) q^n) = 1$. -/
theorem qPoly_generating_series {K : Type*} [Field K] (g : ℕ → K) (z : K) :
    PowerSeries.mk (fun n ↦ (qPoly g n).eval z) *
        (1 - PowerSeries.C z * PowerSeries.mk fun n ↦ if n = 0 then 0 else g n) =
      1 := by
  let Q : PowerSeries K := PowerSeries.mk fun n ↦ (qPoly g n).eval z
  let G : PowerSeries K := PowerSeries.mk fun n ↦ if n = 0 then 0 else g n
  change Q * (1 - PowerSeries.C z * G) = 1
  ext n
  cases n with
  | zero =>
    simp [Q, G, PowerSeries.coeff_mul]
  | succ m =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      mul_comm Q (PowerSeries.C z * G), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (PowerSeries.C z * G) * PowerSeries.coeff j Q)]
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    have h0 : PowerSeries.coeff 0 (PowerSeries.C z * G) = 0 := by
      simp [G]
    rw [h0, zero_mul, zero_add, ico_one_succ (m + 1)]
    have hsum :
        ∑ k ∈ Finset.Icc 1 (m + 1),
            PowerSeries.coeff k (PowerSeries.C z * G) * PowerSeries.coeff (m + 1 - k) Q =
          PowerSeries.coeff (m + 1) Q := by
      calc
        ∑ k ∈ Finset.Icc 1 (m + 1),
            PowerSeries.coeff k (PowerSeries.C z * G) * PowerSeries.coeff (m + 1 - k) Q
          = ∑ k ∈ Finset.Icc 1 (m + 1), (z * g k) * (qPoly g (m + 1 - k)).eval z := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk1 : k ≠ 0 := by
                have := (Finset.mem_Icc.mp hk).1
                omega
              simp [Q, G, hk1]
        _ = z * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (qPoly g (m + 1 - k)).eval z := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = (qPoly g (m + 1)).eval z := (eval_qPoly_succ g m z).symm
        _ = PowerSeries.coeff (m + 1) Q := by simp [Q]
    rw [hsum, sub_self]

/-- Converse uniqueness for `qPoly`: any power series `F` satisfying
$F \cdot (1 - z \sum_{n=1}^\infty g(n) q^n) = 1$ has `n`-th coefficient `(qPoly g n).eval z`. -/
theorem coeff_eq_eval_qPoly_of_mul_eq_one {K : Type*} [Field K] (g : ℕ → K) (z : K)
    {F : PowerSeries K}
    (hF : F * (1 - PowerSeries.C z * PowerSeries.mk fun n ↦ if n = 0 then 0 else g n) = 1)
    (n : ℕ) :
    F.coeff n = (qPoly g n).eval z := by
  let Q : PowerSeries K := PowerSeries.mk fun m ↦ (qPoly g m).eval z
  let H : PowerSeries K :=
    1 - PowerSeries.C z * PowerSeries.mk fun m ↦ if m = 0 then 0 else g m
  have hQ : Q * H = 1 := qPoly_generating_series g z
  have hFH : F * H = 1 := hF
  have hFQ : F = Q := by
    calc
      F = (Q * H) * F := by rw [hQ, one_mul]
      _ = Q * (F * H) := by ring
      _ = Q := by rw [hFH, mul_one]
  rw [hFQ]
  simp [Q]

/-- Differential characterization of `pPoly`: any power series `F` over a field of characteristic
zero with `constantCoeff F = 1` and $X F' = (z \sum_{n=1}^\infty g(n) X^n) F$ has `n`-th
coefficient `(pPoly g n).eval z`. -/
theorem coeff_eq_eval_pPoly_of_X_mul_derivative {K : Type*} [Field K] [CharZero K]
    (g : ℕ → K) (z : K) {F : PowerSeries K} (hc : PowerSeries.constantCoeff F = 1)
    (hd : PowerSeries.X * PowerSeries.derivative F =
      (PowerSeries.C z * PowerSeries.mk fun n ↦ if n = 0 then 0 else g n) * F)
    (n : ℕ) :
    F.coeff n = (pPoly g n).eval z := by
  let G : PowerSeries K := PowerSeries.mk fun k ↦ if k = 0 then 0 else g k
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, pPoly_zero, eval_one]
    | succ m =>
      have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hd
      have hlhs :
          PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative F) =
            PowerSeries.coeff (m + 1) F * (m + 1 : K) := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have hrhs :
          PowerSeries.coeff (m + 1) ((PowerSeries.C z * G) * F) =
            z * ∑ k ∈ Finset.Icc 1 (m + 1), g k * (pPoly g (m + 1 - k)).eval z := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (PowerSeries.C z * G) * PowerSeries.coeff j F)]
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
        have h0 : PowerSeries.coeff 0 (PowerSeries.C z * G) = 0 := by
          simp [G]
        rw [h0, zero_mul, zero_add, ico_one_succ (m + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_mem := Finset.mem_Icc.mp hk
        have hk0 : k ≠ 0 := by omega
        have hlt : m + 1 - k < m + 1 := by omega
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, G, ite_eq_right hk0]
        rw [ih (m + 1 - k) hlt]
        ring
      rw [hlhs, hrhs] at hcoeff
      have hm_ne : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [eval_pPoly_succ, div_eq_mul_inv, mul_comm z ((m + 1 : K)⁻¹), mul_assoc]
      exact (eq_inv_mul_iff_mul_eq₀ hm_ne).mpr (by rw [mul_comm]; exact hcoeff)

/-- Exponential generating series identity for `pPoly`:
$\exp\left(z \sum_{n=1}^\infty g(n) \frac{q^n}{n}\right) = \sum_{n=0}^\infty P_n^g(z) q^n$. -/
theorem pPoly_generating_series {K : Type*} [Field K] [Algebra ℚ K] (g : ℕ → K) (z : K) :
    (PowerSeries.exp K).subst
        (PowerSeries.C z * PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : K)) =
      PowerSeries.mk fun n ↦ (pPoly g n).eval z := by
  have : CharZero K := ⟨fun a b hab ↦
    Nat.cast_injective (R := ℚ) ((algebraMap ℚ K).injective (by simpa using hab))⟩
  let A : PowerSeries K :=
    PowerSeries.C z * PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : K)
  let G : PowerSeries K := PowerSeries.mk fun n ↦ if n = 0 then 0 else g n
  have hA_const : PowerSeries.constantCoeff A = 0 := by
    simp [A, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hA_subst : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hA_const
  let E : PowerSeries K := (PowerSeries.exp K).subst A
  have hE_const : PowerSeries.constantCoeff E = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hA_const,
      PowerSeries.constantCoeff_exp, map_one]
  have hXA : PowerSeries.X * PowerSeries.derivative A = PowerSeries.C z * G := by
    ext n
    cases n with
    | zero =>
      simp [A, G]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have hm_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [A, G, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      rw [mul_assoc, div_mul_cancel₀ _ hm_ne]
  have hE_ode : PowerSeries.X * PowerSeries.derivative E = (PowerSeries.C z * G) * E := by
    have hderiv : PowerSeries.derivative E = E * PowerSeries.derivative A := by
      dsimp [E]
      rw [PowerSeries.derivative_subst hA_subst, PowerSeries.derivative_exp]
    calc
      PowerSeries.X * PowerSeries.derivative E
        = PowerSeries.X * (E * PowerSeries.derivative A) := by rw [hderiv]
      _ = (PowerSeries.X * PowerSeries.derivative A) * E := by ring
      _ = (PowerSeries.C z * G) * E := by rw [hXA]
  ext n
  rw [PowerSeries.coeff_mk]
  exact coeff_eq_eval_pPoly_of_X_mul_derivative g z hE_const hE_ode n

end GeneratingSeries

section GrowthSeries

open scoped ENNReal

/-- Coefficient sequence of the first growth series $G_1(T) = \sum_{k=1}^\infty |g(k+1)| T^k$,
extended by `0` at index `0`. -/
noncomputable def gOneCoeff (g : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else (‖g (k + 1)‖ : ℂ)

/-- Definitional expansion of `gOneCoeff`. -/
theorem gOneCoeff_def (g : ℕ → ℂ) (k : ℕ) :
    gOneCoeff g k = if k = 0 then 0 else (‖g (k + 1)‖ : ℂ) := by
  rfl

/-- Value of `gOneCoeff` at `0`. -/
@[simp]
theorem gOneCoeff_zero (g : ℕ → ℂ) : gOneCoeff g 0 = 0 := by
  rfl

/-- Radius of convergence of the first growth series $G_1(T)$. -/
noncomputable def gOneRadius (g : ℕ → ℂ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g)).radius

/-- Definitional expansion of `gOneRadius`. -/
theorem gOneRadius_def (g : ℕ → ℂ) :
    gOneRadius g = (FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g)).radius := by
  rfl

/-- The `k`-th term of the first growth series $G_1(T)$ at `T : ℝ`. -/
noncomputable def gOneTerm (g : ℕ → ℂ) (T : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ‖g (k + 1)‖ * T ^ k

/-- Definitional expansion of `gOneTerm`. -/
theorem gOneTerm_def (g : ℕ → ℂ) (T : ℝ) (k : ℕ) :
    gOneTerm g T k = if k = 0 then 0 else ‖g (k + 1)‖ * T ^ k := by
  rfl

/-- Value of `gOneTerm` at `0`. -/
@[simp]
theorem gOneTerm_zero (g : ℕ → ℂ) (T : ℝ) : gOneTerm g T 0 = 0 := by
  rfl

/-- Explicit form of `gOneTerm g T k` for `1 ≤ k`. -/
theorem gOneTerm_of_one_le (g : ℕ → ℂ) (T : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gOneTerm g T k = ‖g (k + 1)‖ * T ^ k := by
  simp [gOneTerm, Nat.ne_of_gt hk]

/-- The first growth series $G_1(T) = \sum_{k=1}^\infty |g(k+1)| T^k$. -/
noncomputable def gOneSeries (g : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∑' k : ℕ, gOneTerm g T k

/-- Definitional expansion of `gOneSeries`. -/
theorem gOneSeries_def (g : ℕ → ℂ) (T : ℝ) :
    gOneSeries g T = ∑' k : ℕ, gOneTerm g T k := by
  rfl

/-- Coefficient sequence of the second growth series
$G_2(T) = \sum_{k=2}^\infty |g(k+1) - g(2) g(k)| T^k$, extended by `0` for `k < 2`. -/
noncomputable def gTwoCoeff (g : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k < 2 then 0 else (‖g (k + 1) - g 2 * g k‖ : ℂ)

/-- Definitional expansion of `gTwoCoeff`. -/
theorem gTwoCoeff_def (g : ℕ → ℂ) (k : ℕ) :
    gTwoCoeff g k = if k < 2 then 0 else (‖g (k + 1) - g 2 * g k‖ : ℂ) := by
  rfl

/-- Value of `gTwoCoeff` for `k < 2`. -/
@[simp]
theorem gTwoCoeff_lt_two (g : ℕ → ℂ) {k : ℕ} (hk : k < 2) : gTwoCoeff g k = 0 := by
  simp [gTwoCoeff, hk]

/-- Radius of convergence of the second growth series $G_2(T)$. -/
noncomputable def gTwoRadius (g : ℕ → ℂ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g)).radius

/-- Definitional expansion of `gTwoRadius`. -/
theorem gTwoRadius_def (g : ℕ → ℂ) :
    gTwoRadius g = (FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g)).radius := by
  rfl

/-- The `k`-th term of the second growth series $G_2(T)$ at `T : ℝ`. -/
noncomputable def gTwoTerm (g : ℕ → ℂ) (T : ℝ) (k : ℕ) : ℝ :=
  if k < 2 then 0 else ‖g (k + 1) - g 2 * g k‖ * T ^ k

/-- Definitional expansion of `gTwoTerm`. -/
theorem gTwoTerm_def (g : ℕ → ℂ) (T : ℝ) (k : ℕ) :
    gTwoTerm g T k = if k < 2 then 0 else ‖g (k + 1) - g 2 * g k‖ * T ^ k := by
  rfl

/-- Value of `gTwoTerm` for `k < 2`. -/
@[simp]
theorem gTwoTerm_lt_two (g : ℕ → ℂ) (T : ℝ) {k : ℕ} (hk : k < 2) : gTwoTerm g T k = 0 := by
  simp [gTwoTerm, hk]

/-- Explicit form of `gTwoTerm g T k` for `2 ≤ k`. -/
theorem gTwoTerm_of_two_le (g : ℕ → ℂ) (T : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    gTwoTerm g T k = ‖g (k + 1) - g 2 * g k‖ * T ^ k := by
  simp [gTwoTerm, Nat.not_lt.mpr hk]

/-- The second growth series $G_2(T) = \sum_{k=2}^\infty |g(k+1) - g(2) g(k)| T^k$. -/
noncomputable def gTwoSeries (g : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∑' k : ℕ, gTwoTerm g T k

/-- Definitional expansion of `gTwoSeries`. -/
theorem gTwoSeries_def (g : ℕ → ℂ) (T : ℝ) :
    gTwoSeries g T = ∑' k : ℕ, gTwoTerm g T k := by
  rfl

/-- Threshold constant $\kappa_\varepsilon = \frac{1}{1 - \varepsilon} \frac{1}{T}$ for the
first growth estimate. -/
noncomputable def kappaA (ε T : ℝ) : ℝ :=
  1 / (1 - ε) * (1 / T)

/-- Definitional expansion of `kappaA`. -/
theorem kappaA_def (ε T : ℝ) :
    kappaA ε T = 1 / (1 - ε) * (1 / T) := by
  rfl

/-- Threshold constant $\kappa_\varepsilon = \frac{1}{1 - \varepsilon} (\frac{1}{T} + |g(2)|)$
for the shifted growth estimate. -/
noncomputable def kappaB (g : ℕ → ℂ) (ε T : ℝ) : ℝ :=
  1 / (1 - ε) * (1 / T + ‖g 2‖)

/-- Definitional expansion of `kappaB`. -/
theorem kappaB_def (g : ℕ → ℂ) (ε T : ℝ) :
    kappaB g ε T = 1 / (1 - ε) * (1 / T + ‖g 2‖) := by
  rfl

private lemma norm_ofScalars_gOneCoeff_mul_pow (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g) k‖ *
        ((⟨T, hT⟩ : NNReal) : ℝ) ^ k =
      gOneTerm g T k := by
  rw [FormalMultilinearSeries.ofScalars_norm]
  by_cases hk : k = 0
  · subst hk
    simp [gOneCoeff, gOneTerm]
  · simp only [gOneCoeff, gOneTerm, hk, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _)]

private lemma norm_ofScalars_gTwoCoeff_mul_pow (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g) k‖ *
        ((⟨T, hT⟩ : NNReal) : ℝ) ^ k =
      gTwoTerm g T k := by
  rw [FormalMultilinearSeries.ofScalars_norm]
  by_cases hk : k < 2
  · simp [gTwoCoeff, gTwoTerm, hk]
  · simp only [gTwoCoeff, gTwoTerm, hk, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _)]

/-- Summability of `gOneTerm g T` for `0 ≤ T` strictly inside `gOneRadius g`. -/
theorem summable_gOneTerm_of_lt_radius {g : ℕ → ℂ} {T : ℝ} (hT₀ : 0 ≤ T)
    (hT : ENNReal.ofReal T < gOneRadius g) :
    Summable (gOneTerm g T) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hT₀, gOneRadius_def] at hT
  have hfun :
      (fun k ↦ ‖FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g) k‖ *
        ((⟨T, hT₀⟩ : NNReal) : ℝ) ^ k) = gOneTerm g T :=
    _root_.funext (norm_ofScalars_gOneCoeff_mul_pow g hT₀)
  exact hfun ▸ (FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g)).summable_norm_mul_pow hT

/-- Summability of `gTwoTerm g T` for `0 ≤ T` strictly inside `gTwoRadius g`. -/
theorem summable_gTwoTerm_of_lt_radius {g : ℕ → ℂ} {T : ℝ} (hT₀ : 0 ≤ T)
    (hT : ENNReal.ofReal T < gTwoRadius g) :
    Summable (gTwoTerm g T) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hT₀, gTwoRadius_def] at hT
  have hfun :
      (fun k ↦ ‖FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g) k‖ *
        ((⟨T, hT₀⟩ : NNReal) : ℝ) ^ k) = gTwoTerm g T :=
    _root_.funext (norm_ofScalars_gTwoCoeff_mul_pow g hT₀)
  exact hfun ▸ (FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g)).summable_norm_mul_pow hT

/-- If `gOneTerm g T` is summable for `0 ≤ T`, then `ENNReal.ofReal T ≤ gOneRadius g`. -/
theorem le_gOneRadius_of_summable {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gOneTerm g T)) :
    ENNReal.ofReal T ≤ gOneRadius g := by
  rw [ENNReal.ofReal_eq_coe_nnreal hT, gOneRadius_def]
  have hfun :
      (fun k ↦ ‖FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g) k‖ *
        ((⟨T, hT⟩ : NNReal) : ℝ) ^ k) = gOneTerm g T :=
    _root_.funext (norm_ofScalars_gOneCoeff_mul_pow g hT)
  exact (FormalMultilinearSeries.ofScalars ℂ (gOneCoeff g)).le_radius_of_summable (hfun ▸ hs)

/-- If `gTwoTerm g T` is summable for `0 ≤ T`, then `ENNReal.ofReal T ≤ gTwoRadius g`. -/
theorem le_gTwoRadius_of_summable {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gTwoTerm g T)) :
    ENNReal.ofReal T ≤ gTwoRadius g := by
  rw [ENNReal.ofReal_eq_coe_nnreal hT, gTwoRadius_def]
  have hfun :
      (fun k ↦ ‖FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g) k‖ *
        ((⟨T, hT⟩ : NNReal) : ℝ) ^ k) = gTwoTerm g T :=
    _root_.funext (norm_ofScalars_gTwoCoeff_mul_pow g hT)
  exact (FormalMultilinearSeries.ofScalars ℂ (gTwoCoeff g)).le_radius_of_summable (hfun ▸ hs)

/-- Nonnegativity of `gOneTerm g T k` for `0 ≤ T`. -/
theorem gOneTerm_nonneg (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    0 ≤ gOneTerm g T k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [gOneTerm_def, ite_eq_right hk]
    positivity

/-- Nonnegativity of `gTwoTerm g T k` for `0 ≤ T`. -/
theorem gTwoTerm_nonneg (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    0 ≤ gTwoTerm g T k := by
  by_cases hk : k < 2
  · simp [hk]
  · rw [gTwoTerm_def, ite_eq_right hk]
    positivity

/-- Nonnegativity of `gOneSeries g T` for `0 ≤ T`. -/
theorem gOneSeries_nonneg (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ gOneSeries g T := by
  rw [gOneSeries_def]
  exact tsum_nonneg (gOneTerm_nonneg g hT)

/-- Nonnegativity of `gTwoSeries g T` for `0 ≤ T`. -/
theorem gTwoSeries_nonneg (g : ℕ → ℂ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ gTwoSeries g T := by
  rw [gTwoSeries_def]
  exact tsum_nonneg (gTwoTerm_nonneg g hT)

/-- Monotonicity of `gOneSeries` on `[0, R)` (and whenever the upper point is summable). -/
theorem gOneSeries_mono {g : ℕ → ℂ} {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂)
    (hs : Summable (gOneTerm g T₂)) :
    gOneSeries g T₁ ≤ gOneSeries g T₂ := by
  have hle : ∀ k, gOneTerm g T₁ k ≤ gOneTerm g T₂ k := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [gOneTerm_def, hk, ↓reduceIte]
      gcongr
  have hs₁ : Summable (gOneTerm g T₁) :=
    Summable.of_nonneg_of_le (gOneTerm_nonneg g h₁) hle hs
  rw [gOneSeries_def, gOneSeries_def]
  exact hs₁.tsum_le_tsum hle hs

/-- Monotonicity of `gTwoSeries` on `[0, R)` (and whenever the upper point is summable). -/
theorem gTwoSeries_mono {g : ℕ → ℂ} {T₁ T₂ : ℝ} (h₁ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂)
    (hs : Summable (gTwoTerm g T₂)) :
    gTwoSeries g T₁ ≤ gTwoSeries g T₂ := by
  have hle : ∀ k, gTwoTerm g T₁ k ≤ gTwoTerm g T₂ k := by
    intro k
    by_cases hk : k < 2
    · simp [hk]
    · simp only [gTwoTerm_def, hk, ↓reduceIte]
      gcongr
  have hs₁ : Summable (gTwoTerm g T₁) :=
    Summable.of_nonneg_of_le (gTwoTerm_nonneg g h₁) hle hs
  rw [gTwoSeries_def, gTwoSeries_def]
  exact hs₁.tsum_le_tsum hle hs

/-- Finite partial sums of `gOneTerm` are bounded above by `gOneSeries`. -/
theorem sum_Icc_gOneTerm_le {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gOneTerm g T)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, gOneTerm g T k ≤ gOneSeries g T := by
  rw [gOneSeries_def]
  exact hs.sum_le_tsum (Finset.Icc 1 n) (fun k _ ↦ gOneTerm_nonneg g hT k)

/-- Finite partial sums of `‖g (k + 1)‖ * T ^ k` over `1 ≤ k ≤ n` are bounded by `gOneSeries`. -/
theorem sum_Icc_norm_mul_pow_le_gOneSeries {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gOneTerm g T)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ‖g (k + 1)‖ * T ^ k ≤ gOneSeries g T := by
  have hcongr :
      ∑ k ∈ Finset.Icc 1 n, ‖g (k + 1)‖ * T ^ k = ∑ k ∈ Finset.Icc 1 n, gOneTerm g T k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (gOneTerm_of_one_le g T (Finset.mem_Icc.mp hk).1).symm
  rw [hcongr]
  exact sum_Icc_gOneTerm_le hT hs n

/-- Finite partial sums of `gTwoTerm` are bounded above by `gTwoSeries`. -/
theorem sum_Icc_gTwoTerm_le {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gTwoTerm g T)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, gTwoTerm g T k ≤ gTwoSeries g T := by
  rw [gTwoSeries_def]
  exact hs.sum_le_tsum (Finset.Icc 2 n) (fun k _ ↦ gTwoTerm_nonneg g hT k)

/-- Finite partial sums of `‖g (k + 1) - g 2 * g k‖ * T ^ k` over `2 ≤ k ≤ n` are bounded by
`gTwoSeries`. -/
theorem sum_Icc_norm_sub_mul_pow_le_gTwoSeries {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gTwoTerm g T)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, ‖g (k + 1) - g 2 * g k‖ * T ^ k ≤ gTwoSeries g T := by
  have hcongr :
      ∑ k ∈ Finset.Icc 2 n, ‖g (k + 1) - g 2 * g k‖ * T ^ k =
        ∑ k ∈ Finset.Icc 2 n, gTwoTerm g T k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (gTwoTerm_of_two_le g T (Finset.mem_Icc.mp hk).1).symm
  rw [hcongr]
  exact sum_Icc_gTwoTerm_le hT hs n

/-- Lower bound $G_1(T) \ge |g(2)| T$ for `0 ≤ T` from the `k = 1` term. -/
theorem norm_mul_le_gOneSeries {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gOneTerm g T)) :
    ‖g 2‖ * T ≤ gOneSeries g T := by
  have hle := hs.le_tsum 1 (fun k _ ↦ gOneTerm_nonneg g hT k)
  rw [gOneSeries_def]
  simpa [gOneTerm_def] using hle

/-- Lower bound $G_2(T) \ge |g(3) - g(2)^2| T^2$ for `0 ≤ T` from the `k = 2` term. -/
theorem norm_sub_sq_mul_le_gTwoSeries {g : ℕ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable (gTwoTerm g T)) :
    ‖g 3 - g 2 ^ 2‖ * T ^ 2 ≤ gTwoSeries g T := by
  have hle := hs.le_tsum 2 (fun k _ ↦ gTwoTerm_nonneg g hT k)
  rw [gTwoSeries_def]
  simpa [gTwoTerm_def, sq] using hle

/-- Index-shifted representation $G_1(T) = \sum_{k=0}^\infty |g(k+2)| T^{k+1}$. -/
theorem gOneSeries_eq_tsum_succ (g : ℕ → ℂ) (T : ℝ) :
    gOneSeries g T = ∑' k : ℕ, ‖g (k + 2)‖ * T ^ (k + 1) := by
  rw [gOneSeries_def]
  have hshift :
      (fun k : ℕ ↦ ‖g (k + 2)‖ * T ^ (k + 1)) = fun k : ℕ ↦ gOneTerm g T (k + 1) := by
    ext k
    simp [gOneTerm_def]
  rw [hshift]
  by_cases hs : Summable (gOneTerm g T)
  · rw [hs.tsum_eq_zero_add, gOneTerm_zero, zero_add]
  · have hs' : ¬ Summable (fun k ↦ gOneTerm g T (k + 1)) := by
      rwa [summable_nat_add_iff 1]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

/-- Index-shifted representation
$G_2(T) = \sum_{k=0}^\infty |g(k+3) - g(2) g(k+2)| T^{k+2}$. -/
theorem gTwoSeries_eq_tsum_add_two (g : ℕ → ℂ) (T : ℝ) :
    gTwoSeries g T = ∑' k : ℕ, ‖g (k + 3) - g 2 * g (k + 2)‖ * T ^ (k + 2) := by
  rw [gTwoSeries_def]
  have hshift :
      (fun k : ℕ ↦ ‖g (k + 3) - g 2 * g (k + 2)‖ * T ^ (k + 2)) =
        fun k : ℕ ↦ gTwoTerm g T (k + 2) := by
    ext k
    simp [gTwoTerm_def]
  rw [hshift]
  by_cases hs : Summable (gTwoTerm g T)
  · have h1 := hs.tsum_eq_zero_add
    have hs1 : Summable (fun k ↦ gTwoTerm g T (k + 1)) :=
      (summable_nat_add_iff 1).mpr hs
    have h2 := hs1.tsum_eq_zero_add
    rw [h1, h2, gTwoTerm_lt_two g T (by decide), gTwoTerm_lt_two g T (by decide),
      zero_add, zero_add]
  · have hs' : ¬ Summable (fun k ↦ gTwoTerm g T (k + 2)) := by
      rwa [summable_nat_add_iff 2]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

end GrowthSeries

end Papers.arxiv_2101_04654
