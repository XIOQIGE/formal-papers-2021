module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Engel Series Map, Digits, Admissible Sequences, and Cylinders

This module develops the foundational theory of Engel series expansions on $(0, 1)$, including the
Engel series map $T : [0, 1) \to [0, 1)$, the Engel digits $d_n(x)$, the convergent Engel series
representation, the Erdős–Rényi–Szüsz irrationality and digit-growth characterizations, finite and
infinite admissible digit sequences, Engel cylinders and their endpoint/diameter structure, and the
benchmark Engel series expansion of $e - 2$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- **Engel map, digits, and finite expansions**:
  - `engelMap`, `engelMap_mem_Ico`, `engelMap_iterate_eq_zero_of_eq_zero`.
  - `engelDigit`, `engelDigit_one_of_mem_Ioo`, `engelDigit_succ`,
    `engelDigit_succ_eq_one_iterate`.
  - `engelDigit_ne_zero_iff`, `two_le_engelDigit_iff`, `one_le_engelDigit_iff`,
    `engelDigit_le_succ`.
  - `HasFiniteEngelExpansion`, `hasFiniteEngelExpansion_iff`.
- **Engel series expansion, evaluation map, and irrationality**:
  - `engelSeriesTerm`, `engelEvalInf`, `eq_sum_range_engelSeriesTerm_add`.
  - `hasSum_engelSeriesTerm`, `tsum_engelSeriesTerm`.
  - `hasFiniteEngelExpansion_iff_not_irrational`,
    `irrational_iff_not_hasFiniteEngelExpansion`,
    `irrational_iff_forall_two_le_engelDigit`,
    `engelDigit_mono_of_irrational`, `tendsto_engelDigit_atTop_of_irrational`.
- **Admissible sequences and cylinders**:
  - `IsEngelAdmissibleFin`, `IsEngelAdmissibleInf`, `engelCylinder`,
    `mem_engelCylinder_iff_of_one_le`.
  - `engelCylinderLeft`, `engelCylinderRight`, `engelCylinderRight_sub_left`,
    `engelCylinder_eq_Ico`, `diam_engelCylinder`, `ediam_engelCylinder`,
    `diam_engelCylinder_le_two_pow`, `engelCylinder_disjoint_of_ne`,
    `exists_rat_eq_engelCylinderLeft`, `exists_rat_eq_engelCylinderRight`,
    `biUnion_engelCylinder_snoc`.
  - `isEngelAdmissibleFin_iff`, `engelEvalInf_mem_engelCylinder`,
    `engelEvalInf_mem_Ioo`, `irrational_engelEvalInf`, `engelDigit_engelEvalInf`,
    `isEngelAdmissibleInf_iff`.
- **Euler's number benchmark ($e - 2$)**:
  - `exp_one_sub_two_eq_engelEvalInf`, `exp_one_sub_two_mem_Ioo`,
    `irrational_exp_one_sub_two`, `engelDigit_exp_one_sub_two`.

## Source correspondence

- Section 1 (`main.tex`, lines 105–118):
  - Engel series map $T$ and digits $d_n(x)$ (lines 105–109): `engelMap`, `engelDigit`,
    `engelDigit_succ`, `engelDigit_succ_eq_one_iterate`.
  - Engel series expansion (Eq. (2), lines 110–116): `engelSeriesTerm`,
    `eq_sum_range_engelSeriesTerm_add`, `hasSum_engelSeriesTerm`,
    `tsum_engelSeriesTerm`, `HasFiniteEngelExpansion`.
  - Irrationality and digit growth (`[ERS58, p. 7]`, lines 117–118):
    `hasFiniteEngelExpansion_iff_not_irrational`,
    `irrational_iff_not_hasFiniteEngelExpansion`,
    `irrational_iff_forall_two_le_engelDigit`, `engelDigit_mono_of_irrational`,
    `tendsto_engelDigit_atTop_of_irrational`.
  - Engel expansion of $e - 2 = \langle 2, 3, \dots, n + 1, \dots \rangle$ (line 118):
    `exp_one_sub_two_eq_engelEvalInf`, `exp_one_sub_two_mem_Ioo`,
    `irrational_exp_one_sub_two`, `engelDigit_exp_one_sub_two`.
- Section 2 (`main.tex`, lines 168–224):
  - Definition 2.1 (lines 172–179): `IsEngelAdmissibleFin`, `IsEngelAdmissibleInf`.
  - Proposition 2.2 (lines 186–192): `isEngelAdmissibleFin_iff`,
    `isEngelAdmissibleInf_iff`, `engelEvalInf_mem_engelCylinder`,
    `engelDigit_engelEvalInf`.
  - Definition 2.3 (lines 196–202): `engelCylinder`, `mem_engelCylinder_iff_of_one_le`.
  - Proposition 2.4 (lines 210–223): `engelCylinderLeft`,
    `engelCylinderRight`, `engelCylinder_eq_Ico`, `diam_engelCylinder`,
    `ediam_engelCylinder`, `diam_engelCylinder_le_two_pow`,
    `biUnion_engelCylinder_snoc`.
-/

@[expose] public section

open Real

namespace Papers.arxiv_2104_13006

/-! ### 1. Engel series map and digits -/

/-- The Engel series map $T : \mathbb{R} \to \mathbb{R}$, given by
$T(x) = x \lceil 1 / x \rceil - 1$ for $x \in (0, 1)$ and $0$ outside $(0, 1)$. -/
noncomputable def engelMap (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then x * (⌈1 / x⌉₊ : ℝ) - 1 else 0

/-- Definitional unfolding of `Real.engelMap`. -/
theorem engelMap_def (x : ℝ) :
    engelMap x = if 0 < x ∧ x < 1 then x * (⌈1 / x⌉₊ : ℝ) - 1 else 0 :=
  rfl

/-- At $0$, the Engel map evaluates to $0$. -/
@[simp, grind =]
theorem engelMap_zero : engelMap 0 = 0 := by
  simp [engelMap]

/-- Outside $(0, 1)$, `Real.engelMap` vanishes. -/
theorem engelMap_of_not_mem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo 0 1) : engelMap x = 0 := by
  have hnot : ¬ (0 < x ∧ x < 1) := by simpa [Set.mem_Ioo] using hx
  simp [engelMap_def, hnot]

/-- On $(0, 1)$, `Real.engelMap` is given by $x \lceil 1 / x \rceil - 1$. -/
theorem engelMap_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    engelMap x = x * (⌈1 / x⌉₊ : ℝ) - 1 := by
  simp [engelMap_def, hx.1, hx.2]

/-- The Engel map is nonnegative on all of $\mathbb{R}$. -/
theorem engelMap_nonneg (x : ℝ) : 0 ≤ engelMap x := by
  rw [engelMap_def]
  split_ifs with hx
  · have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / x)) hx.1.le
    rw [mul_one_div_cancel hx.1.ne'] at hmul
    linarith
  · exact le_rfl

/-- The Engel map is strictly bounded above by $1$ on all of $\mathbb{R}$. -/
theorem engelMap_lt_one (x : ℝ) : engelMap x < 1 := by
  rw [engelMap_def]
  split_ifs with hx
  · rcases hx with ⟨hx0, hx1⟩
    have hmul := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / x)) hx0
    rw [mul_add, mul_one_div_cancel hx0.ne', mul_one] at hmul
    linarith
  · exact zero_lt_one

/-- Every value of `Real.engelMap` lies in $[0, 1)$. -/
theorem engelMap_mem_Ico (x : ℝ) : engelMap x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨engelMap_nonneg x, engelMap_lt_one x⟩

private lemma engelMap_iterate_zero (k : ℕ) : engelMap^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

private lemma engelMap_iterate_mem_Ico {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (k : ℕ) :
    engelMap^[k] x ∈ Set.Ico (0 : ℝ) 1 := by
  cases k with
  | zero => exact ⟨hx.1.le, hx.2⟩
  | succ k => rw [Function.iterate_succ_apply']; exact engelMap_mem_Ico _

/-- Once an iterate of `Real.engelMap` hits $0$, all subsequent iterates remain $0$. -/
theorem engelMap_iterate_eq_zero_of_eq_zero {k m : ℕ} {x : ℝ}
    (hk : engelMap^[k] x = 0) (hm : k ≤ m) : engelMap^[m] x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add_apply, hk, engelMap_iterate_zero]

/-- The $n$-th Engel digit $d_n(x)$ of a real number $x$ ($1$-indexed, with $d_0(x) = 0$ and
$d_n(x) = 0$ once $T^{n - 1}(x) \notin (0, 1)$). -/
noncomputable def engelDigit (n : ℕ) (x : ℝ) : ℕ :=
  if n = 0 then 0 else
    let y := engelMap^[n - 1] x
    if 0 < y ∧ y < 1 then ⌈1 / y⌉₊ else 0

/-- Definitional unfolding of `Real.engelDigit`. -/
theorem engelDigit_def (n : ℕ) (x : ℝ) :
    engelDigit n x = if n = 0 then 0 else
      let y := engelMap^[n - 1] x
      if 0 < y ∧ y < 1 then ⌈1 / y⌉₊ else 0 :=
  rfl

/-- At index $0$, `Real.engelDigit` vanishes by convention. -/
@[simp, grind =]
theorem engelDigit_zero (x : ℝ) : engelDigit 0 x = 0 := by
  simp [engelDigit]

/-- For $x \in (0, 1)$, the first Engel digit is $d_1(x) = \lceil 1 / x \rceil$. -/
theorem engelDigit_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    engelDigit 1 x = ⌈1 / x⌉₊ := by
  simp [engelDigit, hx.1, hx.2]

/-- For $n \ge 1$ with $T^{n - 1}(x) \in (0, 1)$, the $n$-th Engel digit is
$\lceil 1 / T^{n - 1}(x) \rceil$. -/
theorem engelDigit_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hy : engelMap^[n - 1] x ∈ Set.Ioo 0 1) :
    engelDigit n x = ⌈1 / engelMap^[n - 1] x⌉₊ := by
  have hn0 : n ≠ 0 := by omega
  simp [engelDigit, hn0, hy.1, hy.2]

/-- Shift identity $d_{n + 1}(x) = d_n(T(x))$ for $n \ge 1$. -/
theorem engelDigit_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    engelDigit (n + 1) x = engelDigit n (engelMap x) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [engelDigit_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Function.iterate_succ_apply]

/-- Iterated shift identity $d_{n + 1}(x) = d_1(T^n(x))$ for $n \ge 1$. -/
theorem engelDigit_succ_eq_one_iterate {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    engelDigit (n + 1) x = engelDigit 1 (engelMap^[n] x) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => exact engelDigit_succ le_rfl x
  | succ k _ ih =>
    rw [engelDigit_succ (by omega : 1 ≤ k + 1) x, ih (engelMap x), Function.iterate_succ_apply]

/-- For $n \ge 1$, the $n$-th Engel digit is at least $2$ if and only if
$T^{n - 1}(x) \in (0, 1)$. -/
theorem two_le_engelDigit_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} :
    2 ≤ engelDigit n x ↔ engelMap^[n - 1] x ∈ Set.Ioo 0 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [engelDigit_def, hn0, ↓reduceIte]
  split_ifs with hy
  · refine ⟨fun _ ↦ hy, fun _ ↦ ?_⟩
    have hceil : (1 : ℝ) < (⌈1 / engelMap^[n - 1] x⌉₊ : ℝ) :=
      (one_lt_one_div hy.1 hy.2).trans_le (Nat.le_ceil _)
    exact_mod_cast hceil
  · simp [Set.mem_Ioo, hy]

/-- For $n \ge 1$, the $n$-th Engel digit is at least $1$ if and only if
$T^{n - 1}(x) \in (0, 1)$. -/
theorem one_le_engelDigit_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} :
    1 ≤ engelDigit n x ↔ engelMap^[n - 1] x ∈ Set.Ioo 0 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_trans (by decide : 1 ≤ 2) ((two_le_engelDigit_iff hn).mpr h)⟩
  have hn0 : n ≠ 0 := by omega
  simp only [engelDigit_def, hn0, ↓reduceIte] at h
  split_ifs at h with hy
  · exact hy
  · omega

/-- For $n \ge 1$, the $n$-th Engel digit is nonzero if and only if
$T^{n - 1}(x) \in (0, 1)$. -/
theorem engelDigit_ne_zero_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} :
    engelDigit n x ≠ 0 ↔ engelMap^[n - 1] x ∈ Set.Ioo 0 1 := by
  rw [← Nat.one_le_iff_ne_zero, one_le_engelDigit_iff hn]

/-- Step monotonicity of active Engel digits: if $n \ge 1$ and $T^n(x) \in (0, 1)$, then
$d_n(x) \le d_{n + 1}(x)$. -/
theorem engelDigit_le_succ {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : engelMap^[n] x ∈ Set.Ioo 0 1) :
    engelDigit n x ≤ engelDigit (n + 1) x := by
  have hiter : engelMap (engelMap^[n - 1] x) = engelMap^[n] x := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega]
    exact (Function.iterate_succ_apply' engelMap (n - 1) x).symm
  have hy_map : engelMap (engelMap^[n - 1] x) ∈ Set.Ioo 0 1 := hiter.symm ▸ hx
  have hy : engelMap^[n - 1] x ∈ Set.Ioo 0 1 := by
    by_contra hnot
    rw [engelMap_of_not_mem_Ioo hnot] at hy_map
    exact hy_map.1.false
  set y := engelMap^[n - 1] x
  set d := ⌈1 / y⌉₊
  have hd_eq : engelDigit n x = d := engelDigit_of_mem_Ioo hn hy
  have hd2 : 2 ≤ d := hd_eq ▸ (two_le_engelDigit_iff hn).mpr hy
  have hyz : ((d - 1 : ℕ) : ℝ) * y < 1 :=
    (lt_div_iff₀ hy.1).mp (Nat.lt_ceil.mp (by omega : d - 1 < d))
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ d)
  have hprod : ((d - 1 : ℕ) : ℝ) * engelMap y < 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hmul := mul_lt_mul_of_pos_right hyz hd_pos
    rw [engelMap_of_mem_Ioo hy]
    linarith
  have hlt_ceil : d - 1 < ⌈1 / engelMap y⌉₊ :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ hy_map.1).mpr hprod)
  have hd_succ_eq : engelDigit (n + 1) x = ⌈1 / engelMap y⌉₊ := by
    rw [engelDigit_succ_eq_one_iterate hn x, engelDigit_one_of_mem_Ioo hx, hiter]
  omega

/-- A real number $x$ has a finite Engel series expansion if some positive iterate $T^k(x)$
($k \ge 1$) vanishes. -/
def HasFiniteEngelExpansion (x : ℝ) : Prop :=
  ∃ k ≥ 1, engelMap^[k] x = 0

/-- Definitional unfolding of `Real.HasFiniteEngelExpansion`. -/
theorem hasFiniteEngelExpansion_def (x : ℝ) :
    HasFiniteEngelExpansion x = (∃ k ≥ 1, engelMap^[k] x = 0) :=
  rfl

/-- Characterization of `Real.HasFiniteEngelExpansion`. -/
@[simp, grind =]
theorem hasFiniteEngelExpansion_iff {x : ℝ} :
    HasFiniteEngelExpansion x ↔ ∃ k ≥ 1, engelMap^[k] x = 0 :=
  Iff.rfl

/-! ### 2. Series expansion, evaluation map, and irrationality characterization -/

/-- The $n$-th term ($0$-indexed) of the Engel series of $x$, equal to
$(d_1(x) \cdots d_{n + 1}(x))^{-1}$ when $d_{n + 1}(x) \ne 0$ and $0$ otherwise. -/
noncomputable def engelSeriesTerm (n : ℕ) (x : ℝ) : ℝ :=
  if engelDigit (n + 1) x = 0 then 0
  else (∏ j ∈ Finset.Icc 1 (n + 1), (engelDigit j x : ℝ))⁻¹

/-- Definitional unfolding of `Real.engelSeriesTerm`. -/
theorem engelSeriesTerm_def (n : ℕ) (x : ℝ) :
    engelSeriesTerm n x =
      if engelDigit (n + 1) x = 0 then 0
      else (∏ j ∈ Finset.Icc 1 (n + 1), (engelDigit j x : ℝ))⁻¹ :=
  rfl

/-- Every term of the Engel series is nonnegative. -/
theorem engelSeriesTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ engelSeriesTerm n x := by
  rw [engelSeriesTerm_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- The infinite Engel series evaluation map $\langle \sigma_1, \sigma_2, \dots \rangle =
\sum_{k = 0}^{\infty} (\sigma_1 \cdots \sigma_{k + 1})^{-1}$ for a $1$-indexed sequence
$\sigma : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def engelEvalInf (σ : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹

/-- Definitional unfolding of `Real.engelEvalInf`. -/
theorem engelEvalInf_def (σ : ℕ → ℕ) :
    engelEvalInf σ = ∑' k : ℕ, (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹ :=
  rfl

/-- Exact finite telescoping decomposition of $x \in (0, 1)$ after $m$ steps of the Engel
algorithm. -/
theorem eq_sum_range_engelSeriesTerm_add {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (m : ℕ) :
    x = (∑ k ∈ Finset.range m, engelSeriesTerm k x) +
      (if engelMap^[m] x = 0 then 0
        else engelMap^[m] x * (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ))⁻¹) := by
  induction m with
  | zero => simp [hx.1.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hym : engelMap^[m] x = 0
    · have hym1 := engelMap_iterate_eq_zero_of_eq_zero hym (Nat.le_succ m)
      have hd0 : engelDigit (m + 1) x = 0 := by
        by_contra hne
        have hmem := (engelDigit_ne_zero_iff (Nat.le_add_left 1 m)).mp hne
        simp [hym] at hmem
      simpa [hym, hym1, engelSeriesTerm_def, hd0] using ih
    · have hym_Ico := engelMap_iterate_mem_Ico hx m
      have hym_Ioo : engelMap^[m] x ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hym_Ico.1 (Ne.symm hym), hym_Ico.2⟩
      have hd_ne : engelDigit (m + 1) x ≠ 0 :=
        (engelDigit_ne_zero_iff (Nat.le_add_left 1 m)).mpr (by simpa using hym_Ioo)
      have hd_cast_ne : (engelDigit (m + 1) x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
      have hmap : engelMap^[m + 1] x = engelMap^[m] x * (engelDigit (m + 1) x : ℝ) - 1 := by
        rw [Function.iterate_succ_apply', engelMap_of_mem_Ioo hym_Ioo,
          engelDigit_of_mem_Ioo (Nat.le_add_left 1 m) (by simpa using hym_Ioo)]
        simp
      have hy_decomp : engelMap^[m] x =
          (1 + engelMap^[m + 1] x) * (engelDigit (m + 1) x : ℝ)⁻¹ := by
        have hmul : engelMap^[m] x * (engelDigit (m + 1) x : ℝ) = 1 + engelMap^[m + 1] x := by
          linarith
        calc
          engelMap^[m] x =
              (engelMap^[m] x * (engelDigit (m + 1) x : ℝ)) * (engelDigit (m + 1) x : ℝ)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hd_cast_ne, mul_one]
          _ = (1 + engelMap^[m + 1] x) * (engelDigit (m + 1) x : ℝ)⁻¹ := by rw [hmul]
      have hprod : (∏ j ∈ Finset.Icc 1 (m + 1), (engelDigit j x : ℝ)) =
          (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ)) * (engelDigit (m + 1) x : ℝ) := by
        simpa using Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)
          (fun j ↦ (engelDigit j x : ℝ))
      have hterm : engelSeriesTerm m x =
          (engelDigit (m + 1) x : ℝ)⁻¹ * (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ))⁻¹ := by
        simp [engelSeriesTerm_def, hd_ne, hprod]
      have hrem : (if engelMap^[m + 1] x = 0 then (0 : ℝ)
            else engelMap^[m + 1] x * (∏ j ∈ Finset.Icc 1 (m + 1), (engelDigit j x : ℝ))⁻¹) =
          engelMap^[m + 1] x *
            ((engelDigit (m + 1) x : ℝ)⁻¹ * (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ))⁻¹) := by
        split_ifs with h0
        · simp [h0]
        · rw [hprod, mul_inv_rev]
      have ih' : x = (∑ k ∈ Finset.range m, engelSeriesTerm k x) +
          engelMap^[m] x * (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ))⁻¹ := by
        simpa [hym] using ih
      conv_lhs => rw [ih']
      rw [hterm, hrem, hy_decomp]
      ring

/-- When $T^m(x) = 0$ for $x \in (0, 1)$, $x$ equals the finite sum of its first $m$ Engel series
terms. -/
theorem eq_sum_range_engelSeriesTerm_of_iterate_eq_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {m : ℕ}
    (hm : engelMap^[m] x = 0) :
    x = ∑ k ∈ Finset.range m, engelSeriesTerm k x := by
  have h := eq_sum_range_engelSeriesTerm_add hx m
  simpa [hm] using h

private lemma two_pow_le_prod_engelDigit_of_iterate_ne_zero {x : ℝ} {m : ℕ}
    (hym : engelMap^[m] x ≠ 0) :
    (2 : ℝ) ^ m ≤ ∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ) := by
  calc
    (2 : ℝ) ^ m = ∏ _j ∈ Finset.Icc 1 m, (2 : ℝ) := by simp [Nat.card_Icc]
    _ ≤ ∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ) := by
      gcongr with j hj
      rw [Finset.mem_Icc] at hj
      have hj_ne : engelMap^[j - 1] x ≠ 0 := fun h0 ↦
        hym (engelMap_iterate_eq_zero_of_eq_zero h0 (by omega))
      have hj_Ioo : engelMap^[j - 1] x ∈ Set.Ioo 0 1 := by
        rcases eq_or_ne (j - 1) 0 with _ | hpos
        · by_contra hnot
          have hiter0 : engelMap^[j - 1 + 1] x = 0 := by
            rw [Function.iterate_succ_apply', engelMap_of_not_mem_Ioo hnot]
          exact hym (engelMap_iterate_eq_zero_of_eq_zero hiter0 (by omega))
        · have hIco : engelMap^[j - 1] x ∈ Set.Ico 0 1 := by
            rw [show j - 1 = (j - 2) + 1 by omega, Function.iterate_succ_apply']
            exact engelMap_mem_Ico _
          exact ⟨lt_of_le_of_ne hIco.1 (Ne.symm hj_ne), hIco.2⟩
      exact_mod_cast (two_le_engelDigit_iff hj.1).mpr hj_Ioo

/-- Every $x \in (0, 1)$ is the sum of its Engel series
$\sum_{k = 0}^{\infty} d_1(x)^{-1} \cdots d_{k + 1}(x)^{-1}$. -/
theorem hasSum_engelSeriesTerm {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasSum (fun k ↦ engelSeriesTerm k x) x := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ engelSeriesTerm_nonneg k x)]
  let R : ℕ → ℝ := fun m ↦
    if engelMap^[m] x = 0 then 0
    else engelMap^[m] x * (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ))⁻¹
  have hR_nonneg : ∀ m, 0 ≤ R m := fun m ↦ by
    dsimp [R]; split_ifs with hm
    · exact le_rfl
    · exact mul_nonneg (engelMap_iterate_mem_Ico hx m).1 (by positivity)
  have hR_le : ∀ m, R m ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    dsimp [R]; split_ifs with hm
    · positivity
    · have hIco := engelMap_iterate_mem_Ico hx m
      have hinv := inv_anti₀ (by positivity) (two_pow_le_prod_engelDigit_of_iterate_ne_zero hm)
      calc
        engelMap^[m] x * (∏ j ∈ Finset.Icc 1 m, (engelDigit j x : ℝ))⁻¹
          ≤ 1 * ((2 : ℝ) ^ m)⁻¹ := mul_le_mul hIco.2.le hinv (by positivity) zero_le_one
        _ = (1 / 2 : ℝ) ^ m := by rw [one_mul, ← inv_pow, one_div]
  have hR_tendsto : Filter.Tendsto R Filter.atTop (nhds 0) :=
    squeeze_zero hR_nonneg hR_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hsum_eq : (fun m ↦ ∑ k ∈ Finset.range m, engelSeriesTerm k x) = fun m ↦ x - R m := by
    ext m; have h := eq_sum_range_engelSeriesTerm_add hx m; dsimp [R]; linarith
  rw [hsum_eq]
  simpa using Filter.Tendsto.const_sub x hR_tendsto

/-- For $x \in (0, 1)$, the `tsum` of `Real.engelSeriesTerm` equals $x$. -/
theorem tsum_engelSeriesTerm {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ∑' k, engelSeriesTerm k x = x :=
  (hasSum_engelSeriesTerm hx).tsum_eq

private lemma hasFiniteEngelExpansion_div_nat :
    ∀ (a : ℕ), ∀ {b : ℕ}, 0 < a → a < b → HasFiniteEngelExpansion ((a : ℝ) / (b : ℝ)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha0 hab
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.lt_trans ha0 hab)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    have hx_Ioo : ((a : ℝ) / (b : ℝ)) ∈ Set.Ioo 0 1 :=
      ⟨div_pos ha_pos hb0, (div_lt_one hb0).mpr (by exact_mod_cast hab)⟩
    set d := ⌈1 / ((a : ℝ) / (b : ℝ))⌉₊
    have hinv_eq : 1 / ((a : ℝ) / (b : ℝ)) = (b : ℝ) / (a : ℝ) := one_div_div (a : ℝ) (b : ℝ)
    have hba_le : b ≤ a * d := by
      have hle : (b : ℝ) / (a : ℝ) ≤ (d : ℝ) := hinv_eq ▸ Nat.le_ceil _
      have : (b : ℝ) ≤ (a : ℝ) * (d : ℝ) := by have := (div_le_iff₀ ha_pos).mp hle; linarith
      exact_mod_cast this
    have had_lt : a * d < b + a := by
      have hlt : (d : ℝ) < (b : ℝ) / (a : ℝ) + 1 :=
        hinv_eq ▸ Nat.ceil_lt_add_one (by positivity)
      have : (a : ℝ) * (d : ℝ) < (b : ℝ) + (a : ℝ) := by
        have h := mul_lt_mul_of_pos_left hlt ha_pos
        rw [mul_add, mul_div_cancel₀ _ ha_pos.ne', mul_one] at h
        linarith
      exact_mod_cast this
    set a' := a * d - b
    have ha'_lt : a' < a := by omega
    have hmap_eq : engelMap ((a : ℝ) / (b : ℝ)) = (a' : ℝ) / (b : ℝ) := by
      rw [engelMap_of_mem_Ioo hx_Ioo]
      change ((a : ℝ) / (b : ℝ)) * (d : ℝ) - 1 = (a' : ℝ) / (b : ℝ)
      have hcast : (a' : ℝ) = (a : ℝ) * (d : ℝ) - (b : ℝ) := by simp [a', Nat.cast_sub hba_le]
      rw [hcast]
      field_simp
    rcases eq_or_ne a' 0 with ha'0 | ha'0
    · exact ⟨1, le_rfl, by simp [hmap_eq, ha'0]⟩
    · obtain ⟨k, hk1, hk0⟩ :=
        ih a' ha'_lt (Nat.pos_of_ne_zero ha'0) (Nat.lt_trans ha'_lt hab)
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, hmap_eq, hk0]

/-- A number $x \in (0, 1)$ has a finite Engel series expansion if and only if $x$ is rational
(not irrational). -/
theorem hasFiniteEngelExpansion_iff_not_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasFiniteEngelExpansion x ↔ ¬ Irrational x := by
  constructor
  · rintro ⟨k, _, hk0⟩
    rw [Irrational, not_not, eq_sum_range_engelSeriesTerm_of_iterate_eq_zero hx hk0]
    refine ⟨∑ j ∈ Finset.range k,
      if engelDigit (j + 1) x = 0 then 0
      else (∏ i ∈ Finset.Icc 1 (j + 1), (engelDigit i x : ℚ))⁻¹, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [engelSeriesTerm_def]
    split_ifs <;> simp
  · intro hnot
    rw [Irrational, not_not] at hnot
    rcases hnot with ⟨q, rfl⟩
    have hq0 : 0 < q := by exact_mod_cast hx.1
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
    set a := q.num.toNat
    have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
    have hq_cast : (q : ℝ) = (a : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def, ← ha_eq]; simp
    have hab : a < q.den := by
      have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
      exact_mod_cast (div_lt_one hden_pos).mp (hq_cast ▸ hx.2)
    rw [hq_cast]
    exact hasFiniteEngelExpansion_div_nat a (by omega) hab

/-- A number $x \in (0, 1)$ is irrational if and only if its Engel series expansion is infinite. -/
theorem irrational_iff_not_hasFiniteEngelExpansion {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Irrational x ↔ ¬ HasFiniteEngelExpansion x := by
  rw [hasFiniteEngelExpansion_iff_not_irrational hx, not_not]

/-- A number $x \in (0, 1)$ is irrational if and only if $d_n(x) \ge 2$ for every $n \ge 1$. -/
theorem irrational_iff_forall_two_le_engelDigit {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Irrational x ↔ ∀ n ≥ 1, 2 ≤ engelDigit n x := by
  rw [irrational_iff_not_hasFiniteEngelExpansion hx, hasFiniteEngelExpansion_iff]
  push Not
  constructor
  · intro h n hn
    rw [two_le_engelDigit_iff hn]
    rcases eq_or_lt_of_le hn with rfl | _
    · simpa using hx
    · have hIco := engelMap_iterate_mem_Ico hx (n - 1)
      exact ⟨lt_of_le_of_ne hIco.1 (Ne.symm (h (n - 1) (by omega))), hIco.2⟩
  · intro h k _ hzero
    have hIoo := (two_le_engelDigit_iff (by omega : 1 ≤ k + 1)).mp (h (k + 1) (by omega))
    simp [hzero] at hIoo

/-- For any irrational $x \in (0, 1)$, the Engel digits are non-decreasing:
$d_m(x) \le d_n(x)$ whenever $1 \le m \le n$. -/
theorem engelDigit_mono_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hirr : Irrational x) :
    ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → engelDigit m x ≤ engelDigit n x := by
  intro m n hm hmn
  have hall := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    have hIoo : engelMap^[k] x ∈ Set.Ioo 0 1 := by
      simpa using (two_le_engelDigit_iff (by omega : 1 ≤ k + 1)).mp (hall (k + 1) (by omega))
    exact le_trans ih (engelDigit_le_succ (le_trans hm hmk) hIoo)

private lemma eventually_const_of_mono_bounded (f : ℕ → ℕ)
    (hmono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → f m ≤ f n) :
    ∀ (K N : ℕ), 1 ≤ N → (∀ m ≥ N, f m ≤ f N + K) → ∃ M ≥ N, ∀ m ≥ M, f m = f M := by
  intro K
  induction K with
  | zero =>
    intro N hN hbound
    exact ⟨N, le_rfl, fun m hm ↦ le_antisymm (by simpa using hbound m hm) (hmono hN hm)⟩
  | succ K ih =>
    intro N hN hbound
    by_cases hall : ∀ m ≥ N, f m = f N
    · exact ⟨N, le_rfl, hall⟩
    · push Not at hall
      rcases hall with ⟨N', hNN', hne⟩
      have hlt : f N < f N' := lt_of_le_of_ne (hmono hN hNN') (Ne.symm hne)
      obtain ⟨M, hN'M, hM⟩ := ih N' (le_trans hN hNN') (fun m hm ↦ by
        have hb := hbound m (le_trans hNN' hm); omega)
      exact ⟨M, le_trans hNN' hN'M, hM⟩

/-- For any irrational $x \in (0, 1)$, the Engel digits tend to $+\infty$ as $n \to \infty$. -/
theorem tendsto_engelDigit_atTop_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hirr : Irrational x) :
    Filter.Tendsto (fun n ↦ engelDigit n x) Filter.atTop Filter.atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨B, hB⟩
  have hmono := engelDigit_mono_of_irrational hx hirr
  have hbound : ∀ m ≥ 1, engelDigit m x ≤ engelDigit 1 x + B := fun m hm ↦ by
    rcases hB m with ⟨n, hmn, hnB⟩; have := hmono hm hmn; omega
  obtain ⟨M, hM1, hconst⟩ :=
    eventually_const_of_mono_bounded (fun n ↦ engelDigit n x) hmono B 1 le_rfl hbound
  set y := engelMap^[M - 1] x
  set D := engelDigit M x
  have hall2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  have hD2 : 2 ≤ D := hall2 M hM1
  have hy : y ∈ Set.Ioo 0 1 := (two_le_engelDigit_iff hM1).mp hD2
  have hTy : engelMap y ∈ Set.Ioo 0 1 := by
    have hIoo := (two_le_engelDigit_iff (by omega : 1 ≤ M + 1)).mp (hall2 (M + 1) (by omega))
    have hiter : engelMap y = engelMap^[M] x := by
      dsimp [y]; conv_rhs => rw [show M = (M - 1) + 1 by omega]
      exact (Function.iterate_succ_apply' engelMap (M - 1) x).symm
    rw [hiter]; simpa using hIoo
  have hdigit_y : ∀ j ≥ 1, engelDigit j y = D := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj_gt
    · rcases eq_or_lt_of_le hM1 with rfl | hM_gt
      · rfl
      · have h1 := engelDigit_succ_eq_one_iterate (by omega : 1 ≤ M - 1) x
        rw [show M - 1 + 1 = M by omega] at h1
        exact h1.symm
    · have h1 := engelDigit_succ_eq_one_iterate (by omega : 1 ≤ j - 1) y
      rw [show j - 1 + 1 = j by omega] at h1
      have hiter : engelMap^[j - 1] y = engelMap^[j - 1 + (M - 1)] x :=
        (Function.iterate_add_apply engelMap (j - 1) (M - 1) x).symm
      have h2 := engelDigit_succ_eq_one_iterate (by omega : 1 ≤ j - 1 + (M - 1)) x
      rw [h1, hiter, ← h2]
      exact hconst (j - 1 + (M - 1) + 1) (by omega)
  have hseries_eq : (fun k ↦ engelSeriesTerm k (engelMap y)) = fun k ↦ engelSeriesTerm k y := by
    ext k
    have hTy_digit : ∀ j ≥ 1, engelDigit j (engelMap y) = D := fun j hj ↦ by
      rw [← engelDigit_succ hj y]; exact hdigit_y (j + 1) (by omega)
    rw [engelSeriesTerm_def, engelSeriesTerm_def,
      hTy_digit (k + 1) (by omega), hdigit_y (k + 1) (by omega)]
    have hprod_eq :
        (∏ j ∈ Finset.Icc 1 (k + 1), (engelDigit j (engelMap y) : ℝ)) =
          ∏ j ∈ Finset.Icc 1 (k + 1), (engelDigit j y : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [hTy_digit j hj.1, hdigit_y j hj.1]
    rw [hprod_eq]
  have hy_eq : engelMap y = y :=
    (hasSum_engelSeriesTerm hTy).unique (hseries_eq ▸ hasSum_engelSeriesTerm hy)
  have hD_ceil : ⌈1 / y⌉₊ = D := by
    rw [← engelDigit_one_of_mem_Ioo hy]; exact hdigit_y 1 le_rfl
  have hy_alg : y * (D : ℝ) - 1 = y := by
    rw [← hD_ceil, ← engelMap_of_mem_Ioo hy, hy_eq]
  have hinv_eq : 1 / y = ((D - 1 : ℕ) : ℝ) := by
    have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ D)
    rw [hcast, div_eq_iff hy.1.ne']; linarith
  rw [hinv_eq, Nat.ceil_natCast] at hD_ceil
  omega

/-! ### 3. Admissible sequences and cylinders -/

/-- A finite sequence $\sigma : \mathrm{Fin}\,n \to \mathbb{N}$ is admissible for Engel series if
some $x \in (0, 1)$ has active Engel digits $d_1(x) = \sigma_0, \dots, d_n(x) = \sigma_{n - 1}$. -/
def IsEngelAdmissibleFin (n : ℕ) (σ : Fin n → ℕ) : Prop :=
  ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin n,
    engelMap^[i.1] x ∈ Set.Ioo 0 1 ∧ engelDigit (i.1 + 1) x = σ i

/-- Definitional unfolding of `Real.IsEngelAdmissibleFin`. -/
theorem isEngelAdmissibleFin_def (n : ℕ) (σ : Fin n → ℕ) :
    IsEngelAdmissibleFin n σ =
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin n,
        engelMap^[i.1] x ∈ Set.Ioo 0 1 ∧ engelDigit (i.1 + 1) x = σ i) :=
  rfl

/-- An infinite $1$-indexed sequence $\sigma : \mathbb{N} \to \mathbb{N}$ is admissible for Engel
series if some $x \in (0, 1)$ has active Engel digits $d_k(x) = \sigma_k$ for all $k \ge 1$. -/
def IsEngelAdmissibleInf (σ : ℕ → ℕ) : Prop :=
  ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 1,
    engelMap^[k - 1] x ∈ Set.Ioo 0 1 ∧ engelDigit k x = σ k

/-- Definitional unfolding of `Real.IsEngelAdmissibleInf`. -/
theorem isEngelAdmissibleInf_def (σ : ℕ → ℕ) :
    IsEngelAdmissibleInf σ =
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ 1,
        engelMap^[k - 1] x ∈ Set.Ioo 0 1 ∧ engelDigit k x = σ k) :=
  rfl

/-- The cylinder $I_n(\sigma)$ of order $n$ of the Engel series associated with a finite word
$\sigma : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def engelCylinder (n : ℕ) (σ : Fin n → ℕ) : Set ℝ :=
  {x ∈ Set.Ioo 0 1 | ∀ i : Fin n, engelMap^[i.1] x ∈ Set.Ioo 0 1 ∧ engelDigit (i.1 + 1) x = σ i}

/-- Definitional unfolding of `Real.engelCylinder`. -/
theorem engelCylinder_def (n : ℕ) (σ : Fin n → ℕ) :
    engelCylinder n σ =
      {x ∈ Set.Ioo 0 1 | ∀ i : Fin n,
        engelMap^[i.1] x ∈ Set.Ioo 0 1 ∧ engelDigit (i.1 + 1) x = σ i} :=
  rfl

/-- Membership characterization for `Real.engelCylinder`. -/
@[simp, grind =]
theorem mem_engelCylinder_iff {n : ℕ} {σ : Fin n → ℕ} {x : ℝ} :
    x ∈ engelCylinder n σ ↔
      x ∈ Set.Ioo 0 1 ∧ ∀ i : Fin n,
        engelMap^[i.1] x ∈ Set.Ioo 0 1 ∧ engelDigit (i.1 + 1) x = σ i :=
  Iff.rfl

/-- Every Engel cylinder is contained in $(0, 1)$. -/
theorem engelCylinder_subset_Ioo (n : ℕ) (σ : Fin n → ℕ) :
    engelCylinder n σ ⊆ Set.Ioo 0 1 :=
  fun _ hx ↦ hx.1

/-- The cylinder of order $0$ is $(0, 1)$. -/
@[simp, grind =]
theorem engelCylinder_zero (σ : Fin 0 → ℕ) : engelCylinder 0 σ = Set.Ioo 0 1 := by
  ext x; simp

/-- Finite admissibility of $\sigma$ is equivalent to nonemptiness of `Real.engelCylinder n σ`. -/
theorem isEngelAdmissibleFin_iff_nonempty_engelCylinder {n : ℕ} {σ : Fin n → ℕ} :
    IsEngelAdmissibleFin n σ ↔ (engelCylinder n σ).Nonempty :=
  Iff.rfl

/-- When all entries of $\sigma$ are positive, membership in `Real.engelCylinder` reduces to
$x \in (0, 1)$ and $d_{i + 1}(x) = \sigma_i$ for all $i$. -/
theorem mem_engelCylinder_iff_of_one_le {n : ℕ} {σ : Fin n → ℕ} (hσ : ∀ i, 1 ≤ σ i) {x : ℝ} :
    x ∈ engelCylinder n σ ↔ x ∈ Set.Ioo 0 1 ∧ ∀ i : Fin n, engelDigit (i.1 + 1) x = σ i := by
  rw [mem_engelCylinder_iff]
  refine ⟨fun ⟨hx, hi⟩ ↦ ⟨hx, fun i ↦ (hi i).2⟩, fun ⟨hx, hi⟩ ↦ ⟨hx, fun i ↦ ⟨?_, hi i⟩⟩⟩
  have h1 : 1 ≤ engelDigit (i.1 + 1) x := by rw [hi i]; exact hσ i
  simpa using (one_le_engelDigit_iff (Nat.le_add_left 1 i.1)).mp h1

/-- Left endpoint $\sum_{j = 0}^{n - 1} (\prod_{i \le j} \sigma_i)^{-1}$ of the Engel cylinder
$I_n(\sigma)$. -/
noncomputable def engelCylinderLeft (n : ℕ) (σ : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n, (∏ i ∈ Finset.univ.filter (· ≤ j), (σ i : ℝ))⁻¹

/-- Definitional unfolding of `Real.engelCylinderLeft`. -/
theorem engelCylinderLeft_def (n : ℕ) (σ : Fin n → ℕ) :
    engelCylinderLeft n σ = ∑ j : Fin n, (∏ i ∈ Finset.univ.filter (· ≤ j), (σ i : ℝ))⁻¹ :=
  rfl

/-- Right endpoint of the Engel cylinder $I_n(\sigma)$, equal to
$\sum_{j < n - 1} (\prod_{i \le j} \sigma_i)^{-1} + (\sigma_0 \cdots \sigma_{n - 2}
(\sigma_{n - 1} - 1))^{-1}$ for $n > 0$ and $1$ for $n = 0$. -/
noncomputable def engelCylinderRight (n : ℕ) (σ : Fin n → ℕ) : ℝ :=
  if hn : 0 < n then
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n),
        (∏ i ∈ Finset.univ.filter (· ≤ j), (σ i : ℝ))⁻¹) +
      ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n), (σ i : ℝ)) *
        ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹
  else 1

/-- Definitional unfolding of `Real.engelCylinderRight`. -/
theorem engelCylinderRight_def (n : ℕ) (σ : Fin n → ℕ) :
    engelCylinderRight n σ =
      if hn : 0 < n then
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n),
            (∏ i ∈ Finset.univ.filter (· ≤ j), (σ i : ℝ))⁻¹) +
          ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n), (σ i : ℝ)) *
            ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹
      else 1 :=
  rfl

private lemma filter_le_zero_fin (n : ℕ) :
    Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm h (Fin.zero_le i), fun h ↦ h ▸ le_rfl⟩

private lemma filter_le_succ_fin (n : ℕ) (k : Fin n) :
    Finset.univ.filter (· ≤ k.succ) =
      insert (0 : Fin (n + 1))
        ((Finset.univ.filter (· ≤ k)).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

private lemma filter_le_castSucc_fin (n : ℕ) (m : Fin n) :
    Finset.univ.filter (· ≤ m.castSucc) =
      (Finset.univ.filter (· ≤ m)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  refine Fin.lastCases ?_ (fun r ↦ by simp [Fin.castSucc_inj]) i
  simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]
  exact ⟨fun h ↦ absurd h (not_le.mpr m.2), fun ⟨a, _, ha⟩ ↦ absurd ha (Fin.castSucc_ne_last a)⟩

private lemma filter_lt_pred_fin_castSucc (n : ℕ) :
    Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 + 1 < n + 1) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  refine Fin.lastCases ?_ (fun r ↦ by simp [Fin.castSucc_inj, r.2]) i
  simp only [Fin.val_last, lt_self_iff_false, false_iff, not_exists]
  exact fun a ha ↦ Fin.castSucc_ne_last a ha

/-- Appending a digit $k$ shifts `Real.engelCylinderLeft` by $(\sigma_0 \cdots \sigma_{n - 1}
k)^{-1}$. -/
theorem engelCylinderLeft_snoc (n : ℕ) (σ : Fin n → ℕ) (k : ℕ) :
    engelCylinderLeft (n + 1) (Fin.snoc σ k) =
      engelCylinderLeft n σ + ((∏ i : Fin n, (σ i : ℝ)) * (k : ℝ))⁻¹ := by
  rw [engelCylinderLeft_def, Fin.sum_univ_castSucc]
  congr 1
  · rw [engelCylinderLeft_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [filter_le_castSucc_fin, Finset.prod_map]
    simp [Fin.snoc_castSucc]
  · have hlast : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
      ext i; simp [Fin.le_last]
    rw [hlast, Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Appending a digit $k$ gives `Real.engelCylinderRight (n + 1) (Fin.snoc σ k)` equal to
`engelCylinderLeft n σ` plus $(\sigma_0 \cdots \sigma_{n - 1} (k - 1))^{-1}$. -/
theorem engelCylinderRight_snoc (n : ℕ) (σ : Fin n → ℕ) (k : ℕ) :
    engelCylinderRight (n + 1) (Fin.snoc σ k) =
      engelCylinderLeft n σ + ((∏ i : Fin n, (σ i : ℝ)) * ((k : ℝ) - 1))⁻¹ := by
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  simp only [engelCylinderRight_def, hn1, ↓reduceDIte]
  rw [filter_lt_pred_fin_castSucc, Finset.sum_map, Finset.prod_map]
  congr 1
  · rw [engelCylinderLeft_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [filter_le_castSucc_fin, Finset.prod_map]
    simp [Fin.snoc_castSucc]
  · have hlast : (⟨n + 1 - 1, Nat.sub_lt hn1 zero_lt_one⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp
    rw [hlast]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Difference formula between the right and left endpoints of an Engel cylinder of positive order
when all digits are at least $2$. -/
theorem engelCylinderRight_sub_left {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : ∀ i : Fin n, 2 ≤ σ i) :
    engelCylinderRight n σ - engelCylinderLeft n σ =
      ((∏ i : Fin n, (σ i : ℝ)) * ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hsnoc : σ = Fin.snoc (Fin.init σ) (σ (Fin.last m)) := (Fin.snoc_init_self σ).symm
  conv_lhs => rw [hsnoc, engelCylinderRight_snoc, engelCylinderLeft_snoc]
  have hs2_cast : (2 : ℝ) ≤ (σ (Fin.last m) : ℝ) := by exact_mod_cast hσ (Fin.last m)
  set P := ∏ i : Fin m, (Fin.init σ i : ℝ)
  set s := (σ (Fin.last m) : ℝ)
  have hs_ne : s ≠ 0 := by linarith
  have hs1_ne : s - 1 ≠ 0 := by linarith
  have hlast_eq : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1)) =
      Fin.last m := by ext; simp
  have hprod_eq : (∏ i : Fin (m + 1), (σ i : ℝ)) = P * s := Fin.prod_univ_castSucc _
  rw [hlast_eq, hprod_eq]
  change (engelCylinderLeft m (Fin.init σ) + (P * (s - 1))⁻¹) -
      (engelCylinderLeft m (Fin.init σ) + (P * s)⁻¹) = (P * s * (s - 1))⁻¹
  have halg : (P * (s - 1))⁻¹ - (P * s)⁻¹ = (P * s * (s - 1))⁻¹ := by
    have hdiff : (s - 1)⁻¹ - s⁻¹ = (s * (s - 1))⁻¹ := by
      rw [mul_inv_rev]; field_simp; ring
    rw [mul_inv_rev P (s - 1), mul_inv_rev P s, ← sub_mul, hdiff, ← mul_inv_rev P (s * (s - 1)),
      mul_assoc]
  linarith

private lemma engelCylinderLeft_succ (n : ℕ) (σ : Fin (n + 1) → ℕ) :
    engelCylinderLeft (n + 1) σ =
      (σ 0 : ℝ)⁻¹ + (σ 0 : ℝ)⁻¹ * engelCylinderLeft n (Fin.tail σ) := by
  rw [engelCylinderLeft_def, Fin.sum_univ_succ, filter_le_zero_fin, Finset.prod_singleton]
  congr 1
  rw [engelCylinderLeft_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [filter_le_succ_fin, Finset.prod_insert]
  · rw [Finset.prod_map, mul_inv_rev, mul_comm]
    rfl
  · simp [Fin.succ_ne_zero]

private lemma engelCylinderRight_one (σ : Fin 1 → ℕ) :
    engelCylinderRight 1 σ = ((σ 0 : ℝ) - 1)⁻¹ := by
  conv_lhs => rw [← Fin.snoc_init_self σ]
  rw [engelCylinderRight_snoc]
  simp [engelCylinderLeft_def]

private lemma engelCylinderRight_succ {n : ℕ} (hn : 0 < n) {σ : Fin (n + 1) → ℕ}
    (hσ : ∀ i, 2 ≤ σ i) :
    engelCylinderRight (n + 1) σ =
      (σ 0 : ℝ)⁻¹ + (σ 0 : ℝ)⁻¹ * engelCylinderRight n (Fin.tail σ) := by
  have h1 := engelCylinderRight_sub_left (Nat.succ_pos n) hσ
  have h2 := @engelCylinderRight_sub_left n hn (Fin.tail σ) (fun i ↦ hσ i.succ)
  have hleft := engelCylinderLeft_succ n σ
  have hprod : (∏ i : Fin (n + 1), (σ i : ℝ)) =
      (σ 0 : ℝ) * ∏ i : Fin n, (Fin.tail σ i : ℝ) := Fin.prod_univ_succ _
  have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ : Fin (n + 1)) =
      Fin.succ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by ext; simp only [Fin.val_succ]; omega
  rw [hprod, hlast] at h1
  change engelCylinderRight (n + 1) σ - engelCylinderLeft (n + 1) σ =
    (((σ 0 : ℝ) * ∏ i : Fin n, (Fin.tail σ i : ℝ)) *
      ((Fin.tail σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹ at h1
  rw [mul_assoc, mul_inv_rev (σ 0 : ℝ), mul_comm _ (σ 0 : ℝ)⁻¹, ← h2] at h1
  linarith

private lemma ceil_one_div_eq_iff {t : ℝ} (ht : 0 < t) {d : ℕ} (hd : 2 ≤ d) :
    ⌈1 / t⌉₊ = d ↔ t ∈ Set.Ico (d : ℝ)⁻¹ ((d : ℝ) - 1)⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ d)
  constructor
  · intro hdig
    have h1 : 1 ≤ (d : ℝ) * t := (div_le_iff₀ ht).mp (hdig ▸ Nat.le_ceil (1 / t))
    have h2 : ((d : ℝ) - 1) * t < 1 := by
      rw [← hcast]
      exact (lt_div_iff₀ ht).mp (Nat.lt_ceil.mp (by omega : d - 1 < ⌈1 / t⌉₊))
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd_pos.le)
      rwa [mul_one, inv_mul_cancel_left₀ hd_pos.ne'] at h
    · have h := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hd1_pos)
      rwa [mul_one, inv_mul_cancel_left₀ hd1_pos.ne'] at h
  · rintro ⟨hlo, hhi⟩
    have hmul_lo : 1 ≤ (d : ℝ) * t := by
      have h := mul_le_mul_of_nonneg_left hlo hd_pos.le
      rwa [mul_inv_cancel₀ hd_pos.ne'] at h
    have hmul_hi : ((d : ℝ) - 1) * t < 1 := by
      have h := mul_lt_mul_of_pos_left hhi hd1_pos
      rwa [mul_inv_cancel₀ hd1_pos.ne'] at h
    have hceil_le : ⌈1 / t⌉₊ ≤ d := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr hmul_lo)
    have hlt_ceil : d - 1 < ⌈1 / t⌉₊ :=
      Nat.lt_ceil.mpr ((lt_div_iff₀ ht).mpr (hcast.symm ▸ hmul_hi))
    omega

private lemma mem_Ioo_and_engelDigit_one_eq_iff {d : ℕ} (hd : 2 ≤ d) {x : ℝ} :
    (x ∈ Set.Ioo 0 1 ∧ engelDigit 1 x = d) ↔ x ∈ Set.Ico (d : ℝ)⁻¹ ((d : ℝ) - 1)⁻¹ := by
  constructor
  · rintro ⟨hx, hdig⟩
    rw [engelDigit_one_of_mem_Ioo hx] at hdig
    exact (ceil_one_div_eq_iff hx.1 hd).mp hdig
  · intro hx_Ico
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd2_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hd_pos) hx_Ico.1
    have hmul_hi : ((d : ℝ) - 1) * x < 1 := by
      have h := mul_lt_mul_of_pos_left hx_Ico.2 hd1_pos
      rwa [mul_inv_cancel₀ hd1_pos.ne'] at h
    have hx : x ∈ Set.Ioo 0 1 := ⟨hx0, by nlinarith⟩
    exact ⟨hx, (engelDigit_one_of_mem_Ioo hx).trans ((ceil_one_div_eq_iff hx0 hd).mpr hx_Ico)⟩

private lemma mem_engelCylinder_succ_iff {n : ℕ} (hn : 0 < n) {σ : Fin (n + 1) → ℕ} {x : ℝ} :
    x ∈ engelCylinder (n + 1) σ ↔
      (x ∈ Set.Ioo 0 1 ∧ engelDigit 1 x = σ 0) ∧ engelMap x ∈ engelCylinder n (Fin.tail σ) := by
  rw [mem_engelCylinder_iff, mem_engelCylinder_iff, Fin.forall_fin_succ]
  constructor
  · rintro ⟨hx, h0, hsucc⟩
    have hmap_mem : engelMap x ∈ Set.Ioo 0 1 := by simpa using (hsucc ⟨0, hn⟩).1
    refine ⟨⟨hx, h0.2⟩, hmap_mem, fun k ↦ ?_⟩
    rcases hsucc k with ⟨hk_mem, hk_dig⟩
    refine ⟨by simpa [Function.iterate_succ_apply] using hk_mem, ?_⟩
    rw [← engelDigit_succ (Nat.le_add_left 1 k.1) x]
    simpa [Fin.val_succ, Fin.tail] using hk_dig
  · rintro ⟨⟨hx, h0⟩, _, htail⟩
    refine ⟨hx, ⟨hx, h0⟩, fun k ↦ ?_⟩
    rcases htail k with ⟨hk_mem, hk_dig⟩
    refine ⟨by simpa [Function.iterate_succ_apply] using hk_mem, ?_⟩
    rw [Fin.val_succ, engelDigit_succ (Nat.le_add_left 1 k.1) x]
    exact hk_dig

private lemma engelCylinder_structure_of_monotone :
    ∀ {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}, (∀ i, 2 ≤ σ i) → Monotone σ →
      0 < engelCylinderLeft n σ ∧
      engelCylinderRight n σ ≤ ((σ ⟨0, hn⟩ : ℝ) - 1)⁻¹ ∧
      engelCylinder n σ = Set.Ico (engelCylinderLeft n σ) (engelCylinderRight n σ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro σ hσ _
    have hleft : engelCylinderLeft 1 σ = (σ 0 : ℝ)⁻¹ := by
      rw [engelCylinderLeft_def, Fin.sum_univ_one, filter_le_zero_fin, Finset.prod_singleton]
    have hright : engelCylinderRight 1 σ = ((σ 0 : ℝ) - 1)⁻¹ := engelCylinderRight_one σ
    have hd2 : 2 ≤ σ 0 := hσ 0
    have hd_pos : (0 : ℝ) < (σ 0 : ℝ) := by exact_mod_cast (by omega : 0 < σ 0)
    refine ⟨hleft ▸ inv_pos.mpr hd_pos, hright.le, ?_⟩
    ext x
    rw [mem_engelCylinder_iff, Fin.forall_fin_one, hleft, hright,
      ← mem_Ioo_and_engelDigit_one_eq_iff hd2]
    tauto
  | succ m hm ih =>
    intro σ hσ hmono
    set d := σ 0
    set τ := Fin.tail σ
    have hτ2 : ∀ i : Fin m, 2 ≤ τ i := fun i ↦ hσ i.succ
    have hτ_mono : Monotone τ := fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij)
    obtain ⟨ha', hb', hcyl'⟩ := ih hτ2 hτ_mono
    have hd2 : 2 ≤ d := hσ 0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd2_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hτ0_sub : (d : ℝ) - 1 ≤ (τ ⟨0, hm⟩ : ℝ) - 1 := by
      have : (d : ℝ) ≤ (τ ⟨0, hm⟩ : ℝ) := by exact_mod_cast hmono (Fin.zero_le _)
      linarith
    have hb'_le : engelCylinderRight m τ ≤ ((d : ℝ) - 1)⁻¹ :=
      hb'.trans (inv_anti₀ hd1_pos hτ0_sub)
    have hleft_eq : engelCylinderLeft (m + 1) σ =
        (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * engelCylinderLeft m τ := engelCylinderLeft_succ m σ
    have hright_eq : engelCylinderRight (m + 1) σ =
        (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * engelCylinderRight m τ := engelCylinderRight_succ hm hσ
    have hleft_pos : 0 < engelCylinderLeft (m + 1) σ := by rw [hleft_eq]; positivity
    have hright_le : engelCylinderRight (m + 1) σ ≤ ((d : ℝ) - 1)⁻¹ := by
      rw [hright_eq]
      calc
        (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * engelCylinderRight m τ
          ≤ (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * ((d : ℝ) - 1)⁻¹ := by gcongr
        _ = ((d : ℝ) - 1)⁻¹ := by field_simp; ring
    refine ⟨hleft_pos, hright_le, ?_⟩
    ext x
    rw [mem_engelCylinder_succ_iff hm, hcyl', mem_Ioo_and_engelDigit_one_eq_iff hd2]
    constructor
    · rintro ⟨hx_d, hmap_Ico⟩
      have hx_pair := (mem_Ioo_and_engelDigit_one_eq_iff hd2).mpr hx_d
      have hx_dig : ⌈1 / x⌉₊ = d := (engelDigit_one_of_mem_Ioo hx_pair.1).symm.trans hx_pair.2
      rw [engelMap_of_mem_Ioo hx_pair.1, hx_dig, Set.mem_Ico] at hmap_Ico
      rw [Set.mem_Ico, hleft_eq, hright_eq]
      have h3 : (d : ℝ)⁻¹ * (x * (d : ℝ)) = x := by
        rw [mul_comm x (d : ℝ), inv_mul_cancel_left₀ hd_pos.ne']
      refine ⟨?_, ?_⟩
      · have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + engelCylinderLeft m τ ≤ x * d)
          (inv_nonneg.mpr hd_pos.le)
        linarith
      · have h2 := mul_lt_mul_of_pos_left (by linarith : x * d < 1 + engelCylinderRight m τ)
          (inv_pos.mpr hd_pos)
        linarith
    · intro hx_Ico
      rw [Set.mem_Ico] at hx_Ico
      have hx_lo : (d : ℝ)⁻¹ ≤ x := by
        rw [hleft_eq] at hx_Ico
        have : 0 ≤ (d : ℝ)⁻¹ * engelCylinderLeft m τ := by positivity
        linarith
      have hx_d : x ∈ Set.Ico (d : ℝ)⁻¹ ((d : ℝ) - 1)⁻¹ :=
        ⟨hx_lo, lt_of_lt_of_le hx_Ico.2 hright_le⟩
      have hx_pair := (mem_Ioo_and_engelDigit_one_eq_iff hd2).mpr hx_d
      have hx_dig : ⌈1 / x⌉₊ = d := (engelDigit_one_of_mem_Ioo hx_pair.1).symm.trans hx_pair.2
      refine ⟨hx_d, ?_⟩
      rw [engelMap_of_mem_Ioo hx_pair.1, hx_dig, Set.mem_Ico]
      rw [hleft_eq, hright_eq] at hx_Ico
      have hlo := mul_le_mul_of_nonneg_left hx_Ico.1 hd_pos.le
      have hhi := mul_lt_mul_of_pos_left hx_Ico.2 hd_pos
      rw [mul_add, mul_inv_cancel₀ hd_pos.ne', mul_inv_cancel_left₀ hd_pos.ne'] at hlo hhi
      exact ⟨by linarith, by linarith⟩

/-- Characterization of finite admissible Engel digit sequences: $\sigma : \mathrm{Fin}\,n \to
\mathbb{N}$ is admissible if and only if $\sigma_i \ge 2$ for all $i$ and $\sigma$ is
non-decreasing. -/
theorem isEngelAdmissibleFin_iff {n : ℕ} {σ : Fin n → ℕ} :
    IsEngelAdmissibleFin n σ ↔ (∀ i : Fin n, 2 ≤ σ i) ∧ Monotone σ := by
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨fun i ↦ (hx i).2 ▸ (two_le_engelDigit_iff (Nat.le_add_left 1 i.1)).mpr (hx i).1,
      fun i j hij ↦ ?_⟩
    rw [← (hx i).2, ← (hx j).2]
    have hstep : ∀ k : ℕ, (hk : k < n) → i.1 ≤ k →
        engelDigit (i.1 + 1) x ≤ engelDigit (k + 1) x := by
      intro k hk hik
      induction k, hik using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih =>
        exact le_trans (ih (Nat.lt_of_succ_lt hk))
          (engelDigit_le_succ (Nat.le_add_left 1 m) (hx ⟨m + 1, hk⟩).1)
    exact hstep j.1 j.2 hij
  · rintro ⟨hσ2, hmono⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1 / 2, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have hcyl := (engelCylinder_structure_of_monotone hn hσ2 hmono).2.2
      have hdiff := engelCylinderRight_sub_left hn hσ2
      have hpos : 0 < engelCylinderRight n σ - engelCylinderLeft n σ := by
        rw [hdiff]
        have hprod_pos : 0 < ∏ i : Fin n, (σ i : ℝ) :=
          Finset.prod_pos fun i _ ↦ by have := hσ2 i; exact_mod_cast (by omega : 0 < σ i)
        have hlast_pos : 0 < (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) :=
            by exact_mod_cast hσ2 _
          linarith
        positivity
      rw [isEngelAdmissibleFin_iff_nonempty_engelCylinder, hcyl, Set.nonempty_Ico]
      linarith

/-- For $n > 0$ and an admissible sequence $\sigma : \mathrm{Fin}\,n \to \mathbb{N}$, the Engel
cylinder $I_n(\sigma)$ is the half-open interval
`Set.Ico (engelCylinderLeft n σ) (engelCylinderRight n σ)`. -/
theorem engelCylinder_eq_Ico {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : IsEngelAdmissibleFin n σ) :
    engelCylinder n σ = Set.Ico (engelCylinderLeft n σ) (engelCylinderRight n σ) := by
  obtain ⟨hσ2, hmono⟩ := isEngelAdmissibleFin_iff.mp hσ
  exact (engelCylinder_structure_of_monotone hn hσ2 hmono).2.2

/-- Euclidean diameter formula for an admissible Engel cylinder of order $n > 0$:
$|I_n(\sigma)| = (\sigma_0 \cdots \sigma_{n - 1} (\sigma_{n - 1} - 1))^{-1}$. -/
theorem diam_engelCylinder {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : IsEngelAdmissibleFin n σ) :
    Metric.diam (engelCylinder n σ) =
      ((∏ i : Fin n, (σ i : ℝ)) * ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹ := by
  obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
  have hdiff := engelCylinderRight_sub_left hn hσ2
  have hnonneg : 0 ≤ ((∏ i : Fin n, (σ i : ℝ)) *
      ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹ := by
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, (σ i : ℝ) :=
      Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
    have hlast_nonneg : 0 ≤ (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) := by exact_mod_cast hσ2 _
      linarith
    positivity
  rw [engelCylinder_eq_Ico hn hσ, Real.diam_Ico (by linarith), hdiff]

/-- Extended-real diameter formula for an admissible Engel cylinder of order $n > 0$. -/
theorem ediam_engelCylinder {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : IsEngelAdmissibleFin n σ) :
    Metric.ediam (engelCylinder n σ) =
      ENNReal.ofReal
        (((∏ i : Fin n, (σ i : ℝ)) * ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹) := by
  obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
  rw [engelCylinder_eq_Ico hn hσ, Real.ediam_Ico, engelCylinderRight_sub_left hn hσ2]

/-- Every Engel cylinder of order $n$ has Euclidean diameter at most $(1 / 2)^n$. -/
theorem diam_engelCylinder_le_two_pow (n : ℕ) (σ : Fin n → ℕ) :
    Metric.diam (engelCylinder n σ) ≤ (1 / 2 : ℝ) ^ n := by
  by_cases hσ : IsEngelAdmissibleFin n σ
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [engelCylinder_zero, Real.diam_Ioo zero_le_one]; norm_num
    · rw [diam_engelCylinder hn hσ]
      obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
      have hprod_ge : (2 : ℝ) ^ n ≤ ∏ i : Fin n, (σ i : ℝ) := by
        calc
          (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
          _ ≤ ∏ i : Fin n, (σ i : ℝ) := by gcongr with i; exact_mod_cast hσ2 i
      have hlast_ge : (1 : ℝ) ≤ (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) := by exact_mod_cast hσ2 _
        linarith
      have hmul_ge : (2 : ℝ) ^ n ≤
          (∏ i : Fin n, (σ i : ℝ)) * ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1) := by
        simpa using mul_le_mul hprod_ge hlast_ge zero_le_one (by positivity)
      calc
        ((∏ i : Fin n, (σ i : ℝ)) * ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) - 1))⁻¹
          ≤ ((2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) hmul_ge
        _ = (1 / 2 : ℝ) ^ n := by rw [← inv_pow, one_div]
  · have hemp : engelCylinder n σ = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (mt isEngelAdmissibleFin_iff_nonempty_engelCylinder.mpr hσ)
    rw [hemp, Metric.diam_empty]; positivity

/-- Distinct finite digit words of the same length $n$ define disjoint Engel cylinders. -/
theorem engelCylinder_disjoint_of_ne {n : ℕ} {σ τ : Fin n → ℕ} (hne : σ ≠ τ) :
    Disjoint (engelCylinder n σ) (engelCylinder n τ) := by
  rw [Set.disjoint_left]
  intro x hxσ hxτ
  exact hne (funext fun i ↦ (hxσ.2 i).2.symm.trans (hxτ.2 i).2)

/-- The left endpoint `Real.engelCylinderLeft n σ` is always a rational number. -/
theorem exists_rat_eq_engelCylinderLeft (n : ℕ) (σ : Fin n → ℕ) :
    ∃ q : ℚ, (q : ℝ) = engelCylinderLeft n σ := by
  refine ⟨∑ j : Fin n, (∏ i ∈ Finset.univ.filter (· ≤ j), (σ i : ℚ))⁻¹, ?_⟩
  rw [engelCylinderLeft_def]; push_cast; rfl

/-- The right endpoint `Real.engelCylinderRight n σ` is always a rational number. -/
theorem exists_rat_eq_engelCylinderRight (n : ℕ) (σ : Fin n → ℕ) :
    ∃ q : ℚ, (q : ℝ) = engelCylinderRight n σ := by
  by_cases hn : 0 < n
  · refine ⟨(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n),
        (∏ i ∈ Finset.univ.filter (· ≤ j), (σ i : ℚ))⁻¹) +
      ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n), (σ i : ℚ)) *
        ((σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℚ) - 1))⁻¹, ?_⟩
    simp only [engelCylinderRight_def, hn, ↓reduceDIte]
    push_cast; rfl
  · refine ⟨1, ?_⟩
    simp [engelCylinderRight_def, hn]

/-- Telescoping tail union of $(n + 1)$-st order Engel cylinders: for a non-decreasing sequence
$\sigma : \mathrm{Fin}\,n \to \mathbb{N}$ with $2 \le \sigma_i \le M$ and $M \ge 2$, the union of
$I_{n + 1}(\sigma, k)$ over all $k \ge M$ is the open interval
`(engelCylinderLeft n σ, engelCylinderLeft n σ + ((∏ i, σ i) * (M - 1))⁻¹)`. -/
theorem biUnion_engelCylinder_snoc {n : ℕ} {σ : Fin n → ℕ} (hσ : ∀ i, 2 ≤ σ i)
    (hmono : Monotone σ) {M : ℕ} (hM : 2 ≤ M) (hσM : ∀ i, σ i ≤ M) :
    (⋃ (k : ℕ) (_ : M ≤ k), engelCylinder (n + 1) (Fin.snoc σ k)) =
      Set.Ioo (engelCylinderLeft n σ)
        (engelCylinderLeft n σ + ((∏ i : Fin n, (σ i : ℝ)) * ((M : ℝ) - 1))⁻¹) := by
  set a := engelCylinderLeft n σ
  set P := ∏ i : Fin n, (σ i : ℝ)
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i _ ↦ by have := hσ i; exact_mod_cast (by omega : 0 < σ i)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hadm_snoc : ∀ {k : ℕ}, M ≤ k → IsEngelAdmissibleFin (n + 1) (Fin.snoc σ k) := by
    intro k hk
    rw [isEngelAdmissibleFin_iff]
    refine ⟨fun i ↦ Fin.lastCases (by simp; omega) (fun r ↦ by simp [hσ r]) i, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · intro hij
      rw [le_antisymm (Fin.le_last j) hij]
    · refine Fin.lastCases ?_ (fun s ↦ ?_) j
      · intro _; simp [le_trans (hσM r) hk]
      · intro hij; simp [hmono (Fin.castSucc_le_castSucc_iff.mp hij)]
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨k, hk, hx⟩
    rw [engelCylinder_eq_Ico (Nat.succ_pos n) (hadm_snoc hk),
      engelCylinderLeft_snoc, engelCylinderRight_snoc, Set.mem_Ico] at hx
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hinv_pos : 0 < (P * (k : ℝ))⁻¹ := by positivity
    have hMk : (M : ℝ) - 1 ≤ (k : ℝ) - 1 := by
      have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hinv_le : (P * ((k : ℝ) - 1))⁻¹ ≤ (P * ((M : ℝ) - 1))⁻¹ :=
      inv_anti₀ (mul_pos hP_pos hM1_pos) (mul_le_mul_of_nonneg_left hMk hP_pos.le)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx_lo, hx_hi⟩
    set t := P * (x - a)
    have ht_pos : 0 < t := mul_pos hP_pos (sub_pos.mpr hx_lo)
    have ht_lt : t < ((M : ℝ) - 1)⁻¹ := by
      have hmul := mul_lt_mul_of_pos_left (by linarith : x - a < (P * ((M : ℝ) - 1))⁻¹) hP_pos
      rwa [mul_inv_rev, mul_comm (((M : ℝ) - 1)⁻¹) P⁻¹, mul_inv_cancel_left₀ hP_pos.ne'] at hmul
    set k := ⌈1 / t⌉₊
    have hMk : M ≤ k := by
      have hM_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ M)
      have hprod_lt : ((M - 1 : ℕ) : ℝ) * t < 1 := by
        rw [hM_cast]
        have h := mul_lt_mul_of_pos_left ht_lt hM1_pos
        rwa [mul_inv_cancel₀ hM1_pos.ne'] at h
      have hlt_ceil : M - 1 < k := Nat.lt_ceil.mpr ((lt_div_iff₀ ht_pos).mpr hprod_lt)
      omega
    have ht_Ico : t ∈ Set.Ico (k : ℝ)⁻¹ ((k : ℝ) - 1)⁻¹ :=
      (ceil_one_div_eq_iff ht_pos (le_trans hM hMk)).mp rfl
    refine ⟨k, hMk, ?_⟩
    rw [engelCylinder_eq_Ico (Nat.succ_pos n) (hadm_snoc hMk),
      engelCylinderLeft_snoc, engelCylinderRight_snoc, Set.mem_Ico]
    have hP_cancel : P⁻¹ * t = x - a := inv_mul_cancel_left₀ hP_pos.ne' (x - a)
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left ht_Ico.1 (inv_nonneg.mpr hP_pos.le)
      rw [hP_cancel, mul_comm P⁻¹, ← mul_inv_rev] at h1
      linarith
    · have h1 := mul_lt_mul_of_pos_left ht_Ico.2 (inv_pos.mpr hP_pos)
      rw [hP_cancel, mul_comm P⁻¹, ← mul_inv_rev] at h1
      linarith

private lemma mono_of_step_ge_one {σ : ℕ → ℕ} (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1)) :
    ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → σ i ≤ σ j := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact le_trans ih (hmono k (le_trans hi hik))

private lemma summable_engelEvalInf_term {σ : ℕ → ℕ} (hσ1 : 2 ≤ σ 1)
    (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1)) :
    Summable (fun k : ℕ ↦ (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹) := by
  have hmono_all := mono_of_step_ge_one hmono
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)))
  have hprod : (2 : ℝ) ^ (k + 1) ≤ ∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ) := by
    calc
      (2 : ℝ) ^ (k + 1) = ∏ _j ∈ Finset.Icc 1 (k + 1), (2 : ℝ) := by simp [Nat.card_Icc]
      _ ≤ ∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ) := by
        gcongr with j hj
        rw [Finset.mem_Icc] at hj
        exact_mod_cast le_trans hσ1 (hmono_all le_rfl hj.1)
  calc
    (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ :=
      inv_anti₀ (by positivity) hprod
    _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [← inv_pow, one_div]

private lemma prod_filter_le_eq_prod_Icc {n : ℕ} (σ : ℕ → ℕ) (j : Fin n) :
    (∏ i ∈ Finset.univ.filter (· ≤ j), (σ (i.1 + 1) : ℝ)) =
      ∏ m ∈ Finset.Icc 1 (j.1 + 1), (σ m : ℝ) := by
  have hinj : Function.Injective (fun i : Fin n ↦ i.1 + 1) := fun a b h ↦ by
    dsimp at h; exact Fin.ext (by omega)
  have hmap : Finset.Icc 1 (j.1 + 1) =
      (Finset.univ.filter (· ≤ j)).map ⟨fun i : Fin n ↦ i.1 + 1, hinj⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm1, hmj⟩
      refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
      rw [Fin.le_def]; dsimp; omega
    · rintro ⟨i, hij, h⟩
      dsimp only [Function.Embedding.coeFn_mk] at h
      subst h; rw [Fin.le_def] at hij; exact ⟨by omega, by omega⟩
  rw [hmap, Finset.prod_map]; rfl

private lemma sum_range_eq_engelCylinderLeft (n : ℕ) (σ : ℕ → ℕ) :
    (∑ k ∈ Finset.range n, (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹) =
      engelCylinderLeft n (fun i : Fin n ↦ σ (i.1 + 1)) := by
  rw [engelCylinderLeft_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [prod_filter_le_eq_prod_Icc]

private lemma prod_Icc_split_tail {m : ℕ} (hm : 0 < m) (σ : ℕ → ℕ) (r : ℕ) :
    (∏ j ∈ Finset.Icc 1 (r + (m - 1) + 1), (σ j : ℝ))⁻¹ =
      (∏ j ∈ Finset.Icc 1 (m - 1), (σ j : ℝ))⁻¹ *
        (∏ j ∈ Finset.Icc m (m + r), (σ j : ℝ))⁻¹ := by
  have hidx : r + (m - 1) + 1 = m + r := by omega
  have hunion : Finset.Icc 1 (m + r) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (m + r) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (m + r)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
  rw [hidx, hunion, Finset.prod_union hdisj, mul_inv_rev, mul_comm]

private lemma engelEvalInf_tail_lt {σ : ℕ → ℕ} (hσ1 : 2 ≤ σ 1)
    (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1))
    (htend : Filter.Tendsto σ Filter.atTop Filter.atTop) {m : ℕ} (hm : 0 < m) :
    (∑' r : ℕ, (∏ j ∈ Finset.Icc 1 (r + (m - 1) + 1), (σ j : ℝ))⁻¹) <
      ((∏ j ∈ Finset.Icc 1 (m - 1), (σ j : ℝ)) * ((σ m : ℝ) - 1))⁻¹ := by
  have hmono_all := mono_of_step_ge_one hmono
  have hsum := summable_engelEvalInf_term hσ1 hmono
  set P := ∏ j ∈ Finset.Icc 1 (m - 1), (σ j : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have := le_trans hσ1 (hmono_all le_rfl hj.1)
    exact_mod_cast (by omega : 0 < σ j)
  have hs2 : (2 : ℝ) ≤ (σ m : ℝ) := by exact_mod_cast le_trans hσ1 (hmono_all le_rfl hm)
  set s := (σ m : ℝ)
  have hs_pos : 0 < s := by linarith
  have hs_inv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let f : ℕ → ℝ := fun k ↦ (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹
  let g : ℕ → ℝ := fun r ↦ (P⁻¹ * s⁻¹) * (s⁻¹) ^ r
  have hg_sum : HasSum g ((P * (s - 1))⁻¹) := by
    convert (hasSum_geometric_of_lt_one (inv_nonneg.mpr hs_pos.le) hs_inv_lt).mul_left
      (P⁻¹ * s⁻¹) using 1
    rw [mul_inv_rev]; field_simp
  have hfg_le : ∀ r : ℕ, f (r + (m - 1)) ≤ g r := fun r ↦ by
    dsimp [f, g]; rw [prod_Icc_split_tail hm σ r]
    have htail_ge : s ^ (r + 1) ≤ ∏ j ∈ Finset.Icc m (m + r), (σ j : ℝ) := by
      calc
        s ^ (r + 1) = ∏ _j ∈ Finset.Icc m (m + r), s := by
          simp [Nat.card_Icc, show m + r + 1 - m = r + 1 by omega]
        _ ≤ ∏ j ∈ Finset.Icc m (m + r), (σ j : ℝ) := by
          gcongr with j hj; rw [Finset.mem_Icc] at hj
          change (σ m : ℝ) ≤ (σ j : ℝ)
          exact_mod_cast hmono_all hm hj.1
    calc
      P⁻¹ * (∏ j ∈ Finset.Icc m (m + r), (σ j : ℝ))⁻¹
        ≤ P⁻¹ * (s ^ (r + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htail_ge) (by positivity)
      _ = (P⁻¹ * s⁻¹) * (s⁻¹) ^ r := by rw [← inv_pow, pow_succ', mul_assoc]
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htend) (σ m + 1)
  set q := max N (m + 1)
  have hqm : m < q := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right N (m + 1))
  have hσq : σ m + 1 ≤ σ q := hN q (le_max_left N (m + 1))
  set r₀ := q - m
  have hfg_lt : f (r₀ + (m - 1)) < g r₀ := by
    dsimp [f, g]; rw [prod_Icc_split_tail hm σ r₀, show m + r₀ = q by omega]
    have hsplit_q : (∏ j ∈ Finset.Icc m q, (σ j : ℝ)) =
        (∏ j ∈ Finset.Icc m (q - 1), (σ j : ℝ)) * (σ q : ℝ) := by
      have htop := Finset.prod_Icc_succ_top (by omega : m ≤ q - 1 + 1) (fun j ↦ (σ j : ℝ))
      rwa [show q - 1 + 1 = q by omega] at htop
    have hprod_prev : s ^ r₀ ≤ ∏ j ∈ Finset.Icc m (q - 1), (σ j : ℝ) := by
      calc
        s ^ r₀ = ∏ _j ∈ Finset.Icc m (q - 1), s := by
          simp [Nat.card_Icc, show q - 1 + 1 - m = r₀ by omega]
        _ ≤ ∏ j ∈ Finset.Icc m (q - 1), (σ j : ℝ) := by
          gcongr with j hj; rw [Finset.mem_Icc] at hj
          change (σ m : ℝ) ≤ (σ j : ℝ)
          exact_mod_cast hmono_all hm hj.1
    have hsq_gt : s < (σ q : ℝ) := by
      have : (σ m + 1 : ℝ) ≤ (σ q : ℝ) := by exact_mod_cast hσq
      linarith
    have hprod_gt : s ^ (r₀ + 1) < ∏ j ∈ Finset.Icc m q, (σ j : ℝ) := by
      rw [pow_succ, hsplit_q]
      calc
        s ^ r₀ * s < s ^ r₀ * (σ q : ℝ) := mul_lt_mul_of_pos_left hsq_gt (by positivity)
        _ ≤ (∏ j ∈ Finset.Icc m (q - 1), (σ j : ℝ)) * (σ q : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_prev (by positivity)
    calc
      P⁻¹ * (∏ j ∈ Finset.Icc m q, (σ j : ℝ))⁻¹
        < P⁻¹ * (s ^ (r₀ + 1))⁻¹ :=
          mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) hprod_gt) (inv_pos.mpr hP_pos)
      _ = (P⁻¹ * s⁻¹) * (s⁻¹) ^ r₀ := by rw [← inv_pow, pow_succ', mul_assoc]
  have htsum_lt :=
    Summable.tsum_lt_tsum hfg_le hfg_lt ((summable_nat_add_iff (m - 1)).mpr hsum) hg_sum.summable
  rwa [hg_sum.tsum_eq] at htsum_lt

/-- If $\sigma : \mathbb{N} \to \mathbb{N}$ satisfies $\sigma_1 \ge 2$, $\sigma_k \le
\sigma_{k + 1}$ for all $k \ge 1$, and $\sigma_k \to \infty$, then `Real.engelEvalInf σ` belongs
to every finite cylinder `engelCylinder n (fun i ↦ σ (i.1 + 1))`. -/
theorem engelEvalInf_mem_engelCylinder {σ : ℕ → ℕ} (hσ1 : 2 ≤ σ 1)
    (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1))
    (htend : Filter.Tendsto σ Filter.atTop Filter.atTop) (n : ℕ) :
    engelEvalInf σ ∈ engelCylinder n (fun i : Fin n ↦ σ (i.1 + 1)) := by
  have hmono_all := mono_of_step_ge_one hmono
  have hsum := summable_engelEvalInf_term hσ1 hmono
  suffices hpos_case : ∀ m : ℕ, 0 < m →
      engelEvalInf σ ∈ engelCylinder m (fun i : Fin m ↦ σ (i.1 + 1)) by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [engelCylinder_zero]; exact (hpos_case 1 zero_lt_one).1
    · exact hpos_case n hn
  intro m hm
  set τ : Fin m → ℕ := fun i ↦ σ (i.1 + 1)
  have hτ_adm : IsEngelAdmissibleFin m τ := by
    rw [isEngelAdmissibleFin_iff]
    exact ⟨fun i ↦ le_trans hσ1 (hmono_all le_rfl (Nat.le_add_left 1 i.1)),
      fun i j hij ↦ hmono_all (Nat.le_add_left 1 i.1) (Nat.add_le_add_right hij 1)⟩
  rw [engelCylinder_eq_Ico hm hτ_adm, Set.mem_Ico]
  let f : ℕ → ℝ := fun k ↦ (∏ j ∈ Finset.Icc 1 (k + 1), (σ j : ℝ))⁻¹
  refine ⟨?_, ?_⟩
  · have hsplit := (hsum.sum_add_tsum_nat_add m).symm
    change engelCylinderLeft m τ ≤ ∑' k, f k
    rw [hsplit, sum_range_eq_engelCylinderLeft]
    have htail_nonneg : 0 ≤ ∑' k, f (k + m) := tsum_nonneg fun k ↦ by dsimp [f]; positivity
    linarith
  · have hsplit := (hsum.sum_add_tsum_nat_add (m - 1)).symm
    have htail_lt := engelEvalInf_tail_lt hσ1 hmono htend hm
    have hright_eq : engelCylinderRight m τ =
        (∑ k ∈ Finset.range (m - 1), f k) +
          ((∏ j ∈ Finset.Icc 1 (m - 1), (σ j : ℝ)) * ((σ m : ℝ) - 1))⁻¹ := by
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hτ_snoc : τ = Fin.snoc (fun i : Fin p ↦ σ (i.1 + 1)) (σ (p + 1)) := by
        ext i; refine Fin.lastCases (by simp [τ]) (fun r ↦ by simp [τ, Fin.snoc_castSucc]) i
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [hτ_snoc, engelCylinderRight_snoc, sum_range_eq_engelCylinderLeft]
      congr 3
      have hinj : Function.Injective (fun i : Fin p ↦ i.1 + 1) := fun a b h ↦ by
        dsimp at h; exact Fin.ext (by omega)
      have hmap : Finset.Icc 1 p = Finset.univ.map ⟨fun i : Fin p ↦ i.1 + 1, hinj⟩ := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hj1, hjp⟩ ↦ ⟨⟨j - 1, by omega⟩, by dsimp; omega⟩, ?_⟩
        rintro ⟨i, hi⟩; dsimp only [Function.Embedding.coeFn_mk] at hi
        subst hi; exact ⟨by omega, by omega⟩
      rw [hmap, Finset.prod_map]; rfl
    change ∑' k, f k < engelCylinderRight m τ
    rw [hsplit, hright_eq]
    linarith

/-- If $\sigma_1 \ge 2$, $\sigma_k \le \sigma_{k + 1}$ for all $k \ge 1$, and $\sigma_k \to
\infty$, then `Real.engelEvalInf σ` lies in $(0, 1)$. -/
theorem engelEvalInf_mem_Ioo {σ : ℕ → ℕ} (hσ1 : 2 ≤ σ 1)
    (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1))
    (htend : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    engelEvalInf σ ∈ Set.Ioo 0 1 :=
  (engelEvalInf_mem_engelCylinder hσ1 hmono htend 0).1

/-- Exact digit recovery for `Real.engelEvalInf`: if $\sigma_1 \ge 2$, $\sigma_k \le \sigma_{k + 1}$
for all $k \ge 1$, and $\sigma_k \to \infty$, then $d_n(\langle \sigma \rangle) = \sigma_n$ for
every $n \ge 1$. -/
theorem engelDigit_engelEvalInf {σ : ℕ → ℕ} (hσ1 : 2 ≤ σ 1)
    (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1))
    (htend : Filter.Tendsto σ Filter.atTop Filter.atTop) {n : ℕ} (hn : 1 ≤ n) :
    engelDigit n (engelEvalInf σ) = σ n := by
  have hmem := engelEvalInf_mem_engelCylinder hσ1 hmono htend n
  simpa [Nat.sub_add_cancel hn] using (hmem.2 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).2

/-- If $\sigma_1 \ge 2$, $\sigma_k \le \sigma_{k + 1}$ for all $k \ge 1$, and $\sigma_k \to
\infty$, then `Real.engelEvalInf σ` is irrational. -/
theorem irrational_engelEvalInf {σ : ℕ → ℕ} (hσ1 : 2 ≤ σ 1)
    (hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1))
    (htend : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    Irrational (engelEvalInf σ) := by
  rw [irrational_iff_forall_two_le_engelDigit (engelEvalInf_mem_Ioo hσ1 hmono htend)]
  intro n hn
  rw [engelDigit_engelEvalInf hσ1 hmono htend hn]
  exact le_trans hσ1 (mono_of_step_ge_one hmono le_rfl hn)

/-- Characterization of infinite admissible Engel digit sequences: a $1$-indexed sequence
$\sigma : \mathbb{N} \to \mathbb{N}$ is admissible if and only if $\sigma_1 \ge 2$,
$\sigma_k \le \sigma_{k + 1}$ for all $k \ge 1$, and $\sigma_k \to \infty$. -/
theorem isEngelAdmissibleInf_iff {σ : ℕ → ℕ} :
    IsEngelAdmissibleInf σ ↔
      2 ≤ σ 1 ∧ (∀ k ≥ 1, σ k ≤ σ (k + 1)) ∧ Filter.Tendsto σ Filter.atTop Filter.atTop := by
  constructor
  · rintro ⟨x, hx, hdig⟩
    have hall2 : ∀ n ≥ 1, 2 ≤ engelDigit n x := fun n hn ↦
      (two_le_engelDigit_iff hn).mpr (hdig n hn).1
    have hirr : Irrational x := (irrational_iff_forall_two_le_engelDigit hx).mpr hall2
    refine ⟨(hdig 1 le_rfl).2 ▸ hall2 1 le_rfl, fun k hk ↦ ?_, ?_⟩
    · rw [← (hdig k hk).2, ← (hdig (k + 1) (by omega)).2]
      exact engelDigit_mono_of_irrational hx hirr hk (Nat.le_succ k)
    · refine (tendsto_engelDigit_atTop_of_irrational hx hirr).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact (hdig k hk).2
  · rintro ⟨hσ1, hmono, htend⟩
    refine ⟨engelEvalInf σ, engelEvalInf_mem_Ioo hσ1 hmono htend, fun k hk ↦ ?_⟩
    have hi := (engelEvalInf_mem_engelCylinder hσ1 hmono htend k).2
      ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    simpa [Nat.sub_add_cancel hk] using hi

/-! ### 4. Euler's number benchmark ($e - 2$) -/

private lemma prod_Icc_add_one_eq_factorial (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 (k + 1), ((j + 1 : ℕ) : ℝ)) = ((k + 2).factorial : ℝ) := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 2) (fun j ↦ ((j + 1 : ℕ) : ℝ)),
      ih, Nat.factorial_succ (k + 2)]
    push_cast; ring

/-- Engel series representation $e - 2 = \langle 2, 3, 4, \dots \rangle =
\sum_{k = 0}^{\infty} \frac{1}{(k + 2)!}$. -/
theorem exp_one_sub_two_eq_engelEvalInf :
    Real.exp 1 - 2 = engelEvalInf (fun k ↦ k + 1) := by
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ))⁻¹) (Real.exp 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [one_pow, one_div] using h
  have hinit : (∑ i ∈ Finset.range 2, ((i.factorial : ℝ))⁻¹) = 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp' : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ))⁻¹)
      ((Real.exp 1 - 2) + ∑ i ∈ Finset.range 2, ((i.factorial : ℝ))⁻¹) := by
    rw [hinit, sub_add_cancel]
    exact hexp
  have hshift := (hasSum_nat_add_iff 2).mpr hexp'
  rw [engelEvalInf_def]
  have hterm : (fun k : ℕ ↦ (∏ j ∈ Finset.Icc 1 (k + 1), ((j + 1 : ℕ) : ℝ))⁻¹) =
      fun k : ℕ ↦ (((k + 2).factorial : ℝ))⁻¹ := by
    ext k; rw [prod_Icc_add_one_eq_factorial]
  rw [hterm, hshift.tsum_eq]

/-- The number $e - 2$ lies in the open unit interval $(0, 1)$. -/
theorem exp_one_sub_two_mem_Ioo : Real.exp 1 - 2 ∈ Set.Ioo 0 1 := by
  rw [exp_one_sub_two_eq_engelEvalInf]
  exact engelEvalInf_mem_Ioo le_rfl (fun k _ ↦ by omega) (Filter.tendsto_add_atTop_nat 1)

/-- The number $e - 2$ is irrational. -/
theorem irrational_exp_one_sub_two : Irrational (Real.exp 1 - 2) := by
  rw [exp_one_sub_two_eq_engelEvalInf]
  exact irrational_engelEvalInf le_rfl (fun k _ ↦ by omega) (Filter.tendsto_add_atTop_nat 1)

/-- For every $n \ge 1$, the $n$-th Engel digit of $e - 2$ is $n + 1$. -/
theorem engelDigit_exp_one_sub_two {n : ℕ} (hn : 1 ≤ n) :
    engelDigit n (Real.exp 1 - 2) = n + 1 := by
  rw [exp_one_sub_two_eq_engelEvalInf]
  exact engelDigit_engelEvalInf le_rfl (fun k _ ↦ by omega) (Filter.tendsto_add_atTop_nat 1) hn

end Papers.arxiv_2104_13006
