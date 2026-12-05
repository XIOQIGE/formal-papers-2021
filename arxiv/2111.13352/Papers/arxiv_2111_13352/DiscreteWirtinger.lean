module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13352.DiscreteFourier

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Higher-Order Discrete Wirtinger Inequalities, Stability, and Fourier Rigidity

Formalization of the higher-order discrete Wirtinger inequalities, refined second-order stability
identities, and trigonometric autocorrelation rigidity from Section 4 and Lemma 1 (Section 5) of
`arXiv:2111.13352v2` (*A unified approach to higher order discrete and smooth isoperimetric
inequalities*).

Building on `Papers.«arxiv-2111.13352».DiscreteFourier`, this module defines the Wirtinger
characteristic polynomials `wirtingerQ`, `wirtingerP`, and `wirtingerS`, proves coefficient sign
laws, establishes sharp higher-order Wirtinger and stability bounds with equality
characterizations, proves trigonometric autocorrelation rigidity on `ℤ`, and provides concrete
witnesses on `Fin 6 → ℂ` and `Fin 8 → ℂ`.

## Main declarations

* `Papers.«arxiv-2111.13352».DiscreteFourier.wirtingerQ`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.coeffQ`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.wirtingerP`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.coeffLambda`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.wirtingerS`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.coeffS`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.coeffS_zero_eq_prod`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.coeffS_zero_pos_of_odd`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.coeffS_zero_neg_of_even`.
* `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_Q`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_Q_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_lambda`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_S`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_S_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_Q_stab`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_Q_stab_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_S_stab`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_wirtinger_S_stab_eq_iff`.
* `Papers.«arxiv-2111.13352».DiscreteFourier.autocorrelation_eq_zero_at_most_one_nonzero`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.witnessSixStrict`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.witnessEightStrict`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.witnessSixEq`.

## Source correspondence

* `main.tex` (`arXiv:2111.13352v2`, Section 4 & Section 5):
  - Proposition 1 (`\label{prop1}`): `wirtingerQ`, `coeffQ`, `discrete_wirtinger_Q`,
    `discrete_wirtinger_Q_eq_iff`.
  - Proposition 2 (`\label{prop lambda}`): `wirtingerP`, `coeffLambda`, `discrete_wirtinger_lambda`.
  - Proposition 3 (`\label{prop s}`): `wirtingerS`, `coeffS`, `coeffS_zero_eq_prod`,
    `coeffS_zero_pos_of_odd`, `coeffS_zero_neg_of_even`, `discrete_wirtinger_S`,
    `discrete_wirtinger_S_eq_iff`.
  - Proposition 4 (`\label{prop stab}`):
    `discrete_wirtinger_Q_stab`, `discrete_wirtinger_Q_stab_eq_iff`,
    `discrete_wirtinger_S_stab`, `discrete_wirtinger_S_stab_eq_iff`.
  - Lemma 1 (`\label{lem nonzero}`): `autocorrelation_eq_zero_at_most_one_nonzero`.
  - Lean makes the positive-integer convention (`1 ≤ k`, `1 ≤ m`) explicit and clarifies
    `C_{m,l} = c_{m,l}` and the signed mode range in Proposition 4. Note that
    `discrete_wirtinger_Q`, `discrete_wirtinger_lambda`, and `discrete_wirtinger_S` hold for all
    `m : ℕ` (spectral weights for `m ≥ k / 2` vanish), while `m + 1 ≤ k / 2` is used in the
    stability theorems. At `k = 6, m = 2`, `m + 1 = k / 2 = 3`, so `discrete_wirtinger_S_stab` is
    an equality for every zero-sum vector in `Fin 6 → ℂ`; `witnessSixStrict` and
    `witnessEightStrict` witness strictness.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ZMod

namespace Papers.arxiv_2111_13352.DiscreteFourier


/-! ### Section 3: Characteristic Polynomials `Q_m`, `P_m`, `S_m` and Recurrences -/

section Polynomials

/-- Higher-order Wirtinger polynomial `Q_m(x) = ∏ j ∈ Icc 1 m, (x - 4 * sin²(j * π / k))`. -/
noncomputable def wirtingerQ (k m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (4 * Real.sin (j * Real.pi / k) ^ 2))

/-- Definitional unfolding of `DiscreteFourier.wirtingerQ`. -/
theorem wirtingerQ_def (k m : ℕ) : wirtingerQ k m = ∏ j ∈ Finset.Icc 1 m,
      (Polynomial.X - Polynomial.C (4 * Real.sin (j * Real.pi / k) ^ 2)) := rfl

/-- Coefficients `c_{m,j}` of `wirtingerQ k m`. -/
noncomputable def coeffQ (k m j : ℕ) : ℝ := (wirtingerQ k m).coeff j

/-- Definitional unfolding of `DiscreteFourier.coeffQ`. -/
theorem coeffQ_def (k m : ℕ) : coeffQ k m = fun j : ℕ ↦ (wirtingerQ k m).coeff j := rfl

@[simp, grind =]
theorem coeffQ_apply (k m j : ℕ) : coeffQ k m j = (wirtingerQ k m).coeff j := rfl

/-- Factor polynomial `P_m(x) = ∏ j ∈ Icc 2 m, (x - 4 * sin²(j * π / k))` (`P_1 = 1`). -/
noncomputable def wirtingerP (k m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C (4 * Real.sin (j * Real.pi / k) ^ 2))

/-- Definitional unfolding of `DiscreteFourier.wirtingerP`. -/
theorem wirtingerP_def (k m : ℕ) : wirtingerP k m = ∏ j ∈ Finset.Icc 2 m,
      (Polynomial.X - Polynomial.C (4 * Real.sin (j * Real.pi / k) ^ 2)) := rfl

/-- Coefficients `λ_{m,j}` of `wirtingerP k m`. -/
noncomputable def coeffLambda (k m j : ℕ) : ℝ := (wirtingerP k m).coeff j

/-- Definitional unfolding of `DiscreteFourier.coeffLambda`. -/
theorem coeffLambda_def (k m : ℕ) : coeffLambda k m = fun j : ℕ ↦ (wirtingerP k m).coeff j := rfl

@[simp, grind =]
theorem coeffLambda_apply (k m j : ℕ) : coeffLambda k m j = (wirtingerP k m).coeff j := rfl

/-- Divided-difference polynomial `S_m(x) = (P_m(x) - P_m(a)) / (x - a)` (`a = 4 * sin²(π/k)`). -/
noncomputable def wirtingerS (k m : ℕ) : Polynomial ℝ :=
  (wirtingerP k m) /ₘ (Polynomial.X - Polynomial.C (4 * Real.sin (Real.pi / k) ^ 2))

/-- Definitional unfolding of `DiscreteFourier.wirtingerS`. -/
theorem wirtingerS_def (k m : ℕ) : wirtingerS k m = (wirtingerP k m) /ₘ
      (Polynomial.X - Polynomial.C (4 * Real.sin (Real.pi / k) ^ 2)) := rfl

/-- Coefficients `S_{m,l}` of `S_m` (`S_{m,0} = P_m(4 * sin²(π / k))`). -/
noncomputable def coeffS (k m : ℕ) : ℕ → ℝ
  | 0 => (wirtingerP k m).eval (4 * Real.sin (Real.pi / k) ^ 2)
  | l + 1 => (wirtingerS k m).coeff l

/-- Definitional unfolding of `DiscreteFourier.coeffS`. -/
theorem coeffS_def (k m : ℕ) : coeffS k m = fun l : ℕ ↦ match l with
      | 0 => (wirtingerP k m).eval (4 * Real.sin (Real.pi / k) ^ 2)
      | l + 1 => (wirtingerS k m).coeff l := by ext l; cases l <;> rfl

/-- Piecewise evaluation formula for `DiscreteFourier.coeffS`. -/
theorem coeffS_apply (k m l : ℕ) :
    coeffS k m l = if l = 0 then (wirtingerP k m).eval (4 * Real.sin (Real.pi / k) ^ 2)
      else (wirtingerS k m).coeff (l - 1) := by cases l <;> rfl

@[simp, grind =]
theorem coeffS_zero (k m : ℕ) :
    coeffS k m 0 = (wirtingerP k m).eval (4 * Real.sin (Real.pi / k) ^ 2) := rfl

@[simp, grind =]
theorem coeffS_succ (k m l : ℕ) : coeffS k m (l + 1) = (wirtingerS k m).coeff l := rfl

/-- Evaluation formula for `wirtingerQ k m`. -/
theorem eval_wirtingerQ (k m : ℕ) (x : ℝ) :
    (wirtingerQ k m).eval x = ∏ j ∈ Finset.Icc 1 m, (x - 4 * Real.sin (j * Real.pi / k) ^ 2) := by
  rw [wirtingerQ_def, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Step recurrence for `wirtingerQ`. -/
theorem wirtingerQ_succ (k m : ℕ) : wirtingerQ k (m + 1) =
      (Polynomial.X - Polynomial.C (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)) *
        wirtingerQ k m := by
  rw [wirtingerQ_def, wirtingerQ_def]
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp)]

/-- Factorization `Q_m(x) = (x - 4 * sin²(π / k)) * P_m(x)` for `1 ≤ m`. -/
theorem wirtingerQ_eq_mul_wirtingerP {k m : ℕ} (hm : 1 ≤ m) : wirtingerQ k m =
      (Polynomial.X - Polynomial.C (4 * Real.sin (Real.pi / k) ^ 2)) * wirtingerP k m := by
  rw [wirtingerQ_def, wirtingerP_def]
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), Nat.cast_one, one_mul]

/-- Step recurrence for `wirtingerP` (`1 ≤ m`). -/
theorem wirtingerP_succ {k m : ℕ} (hm : 1 ≤ m) : wirtingerP k (m + 1) =
      (Polynomial.X - Polynomial.C (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)) *
        wirtingerP k m := by
  rw [wirtingerP_def, wirtingerP_def]
  have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp)]

/-- Exact Euclidean relation `(X - C (4 * sin²(π/k))) * S_m + C S_{m,0} = P_m`. -/
theorem wirtingerP_eq_mul_wirtingerS_add (k m : ℕ) :
    (Polynomial.X - Polynomial.C (4 * Real.sin (Real.pi / k) ^ 2)) * wirtingerS k m +
        Polynomial.C (coeffS k m 0) = wirtingerP k m := by
  rw [wirtingerS_def, coeffS_zero, add_comm, ← Polynomial.modByMonic_X_sub_C_eq_C_eval,
    Polynomial.modByMonic_add_div]

/-- Step recurrence for `wirtingerS` (`1 ≤ m`). -/
theorem wirtingerS_succ {k m : ℕ} (hm : 1 ≤ m) : wirtingerS k (m + 1) =
      (Polynomial.X - Polynomial.C (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)) *
          wirtingerS k m + Polynomial.C (coeffS k m 0) := by
  let a : ℝ := 4 * Real.sin (Real.pi / k) ^ 2
  let b : ℝ := 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2
  let q := (Polynomial.X - Polynomial.C b) * wirtingerS k m + Polynomial.C (coeffS k m 0)
  let r := Polynomial.C ((a - b) * coeffS k m 0)
  have hdiv : q * (Polynomial.X - Polynomial.C a) + r = wirtingerP k (m + 1) := by
    have hp := wirtingerP_eq_mul_wirtingerS_add k m
    rw [wirtingerP_succ hm, ← hp]
    dsimp only [q, r]
    change ((Polynomial.X - Polynomial.C b) * wirtingerS k m + Polynomial.C (coeffS k m 0)) *
        (Polynomial.X - Polynomial.C a) + Polynomial.C ((a - b) * coeffS k m 0) =
      (Polynomial.X - Polynomial.C b) *
        ((Polynomial.X - Polynomial.C a) * wirtingerS k m + Polynomial.C (coeffS k m 0))
    simp only [map_mul, map_sub]
    ring
  have hdeg : r.degree < (Polynomial.X - Polynomial.C a).degree := by
    rw [Polynomial.degree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr zero_lt_one)
  have huniq := Polynomial.div_modByMonic_unique q r (Polynomial.monic_X_sub_C a)
    ⟨by rw [mul_comm, add_comm, hdiv], hdeg⟩
  rw [wirtingerS_def]
  dsimp only [a, b, q] at huniq
  exact huniq.1

/-- Natural degree of `wirtingerQ k m` is `m`. -/
theorem natDegree_wirtingerQ (k m : ℕ) : (wirtingerQ k m).natDegree = m := by
  rw [wirtingerQ_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; simp

/-- Coefficients of `wirtingerQ k m` vanish above degree `m`. -/
theorem coeffQ_eq_zero_of_lt {k m j : ℕ} (hj : m < j) : coeffQ k m j = 0 := by
  rw [coeffQ_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_wirtingerQ k m).symm ▸ hj)

/-- Natural degree of `wirtingerP k m` is `m - 1` for `1 ≤ m`. -/
theorem natDegree_wirtingerP {k m : ℕ} (hm : 1 ≤ m) : (wirtingerP k m).natDegree = m - 1 := by
  rw [wirtingerP_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Nat.card_Icc]; omega

/-- Coefficients of `wirtingerP k m` vanish for `m ≤ j` when `1 ≤ m`. -/
theorem coeffLambda_eq_zero_of_le {k m j : ℕ} (hm : 1 ≤ m) (hj : m ≤ j) :
    coeffLambda k m j = 0 := by
  rw [coeffLambda_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_wirtingerP hm]; omega)

/-- Coefficients `coeffS k m l` vanish for `m ≤ l` when `1 ≤ m`. -/
theorem coeffS_eq_zero_of_le {k m l : ℕ} (hm : 1 ≤ m) (hl : m ≤ l) : coeffS k m l = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Nat.succ_eq_add_one] at hl
  rw [coeffS_succ]; refine Polynomial.coeff_eq_zero_of_degree_lt ?_
  by_cases hm1 : m = 1
  · subst hm1
    rw [wirtingerS_def, wirtingerP_def, Finset.Icc_eq_empty (by decide), Finset.prod_empty,
      (Polynomial.divByMonic_eq_zero_iff (Polynomial.monic_X_sub_C _)).mpr
        (by
          rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]
          exact WithBot.coe_lt_coe.mpr zero_lt_one)]
    simp
  · have hp_deg : (wirtingerP k m).natDegree = m - 1 := natDegree_wirtingerP hm
    have hnat : (wirtingerS k m).natDegree = m - 2 := by
      rw [wirtingerS_def, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _),
        hp_deg, Polynomial.natDegree_X_sub_C]
      omega
    have hne_s : wirtingerS k m ≠ 0 := by
      intro hz; have h1 := wirtingerP_eq_mul_wirtingerS_add k m; rw [hz, mul_zero, zero_add] at h1
      have hdeg0 := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_C, hp_deg] at hdeg0; omega
    have hr : m - 2 < r := by omega
    rw [Polynomial.degree_eq_natDegree hne_s, hnat]; exact WithBot.coe_lt_coe.mpr hr

/-- Step recurrence for `coeffQ` at `0`. -/
theorem coeffQ_succ_zero (k m : ℕ) :
    coeffQ k (m + 1) 0 = -(4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2) * coeffQ k m 0 := by
  rw [coeffQ_apply, wirtingerQ_succ, Polynomial.mul_coeff_zero, Polynomial.coeff_sub,
    Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, neg_mul, coeffQ_apply]
  ring

/-- Step recurrence for `coeffQ` at `l + 1`. -/
theorem coeffQ_succ_succ (k m l : ℕ) : coeffQ k (m + 1) (l + 1) =
      coeffQ k m l - 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2 * coeffQ k m (l + 1) := by
  rw [coeffQ_apply, wirtingerQ_succ, Polynomial.coeff_X_sub_C_mul, coeffQ_apply, coeffQ_apply]

/-- `coeffQ k m 0` in terms of `coeffLambda k m 0` (`1 ≤ m`). -/
theorem coeffQ_zero_eq_coeffLambda {k m : ℕ} (hm : 1 ≤ m) :
    coeffQ k m 0 = -(4 * Real.sin (Real.pi / k) ^ 2) * coeffLambda k m 0 := by
  rw [coeffQ_apply, wirtingerQ_eq_mul_wirtingerP hm, Polynomial.mul_coeff_zero,
    Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, neg_mul,
    coeffLambda_apply]
  ring

/-- `coeffQ k m (j + 1)` in terms of `coeffLambda` (`1 ≤ m`). -/
theorem coeffQ_succ_eq_coeffLambda {k m j : ℕ} (hm : 1 ≤ m) : coeffQ k m (j + 1) =
      coeffLambda k m j - 4 * Real.sin (Real.pi / k) ^ 2 * coeffLambda k m (j + 1) := by
  rw [coeffQ_apply, wirtingerQ_eq_mul_wirtingerP hm, Polynomial.coeff_X_sub_C_mul,
    coeffLambda_apply, coeffLambda_apply]

/-- Relation `λ_{m,l} = S_{m,l} - 4 * sin²(π/k) * S_{m, l+1}` for all `l : ℕ`. -/
theorem coeffLambda_eq_coeffS (k m l : ℕ) :
    coeffLambda k m l = coeffS k m l - 4 * Real.sin (Real.pi / k) ^ 2 * coeffS k m (l + 1) := by
  rw [coeffLambda_apply, ← wirtingerP_eq_mul_wirtingerS_add k m, Polynomial.coeff_add]
  cases l with
  | zero =>
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_zero, zero_sub, coeffS_zero, coeffS_succ]; ring
  | succ r => rw [Polynomial.coeff_X_sub_C_mul, Polynomial.coeff_C_succ, add_zero]; simp

/-- Step recurrence for `coeffS` at `0` (`1 ≤ m`). -/
theorem coeffS_succ_zero_eq {k m : ℕ} (hm : 1 ≤ m) : coeffS k (m + 1) 0 =
      (4 * Real.sin (Real.pi / k) ^ 2 - 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2) *
        coeffS k m 0 := by
  rw [coeffS_zero, wirtingerP_succ hm, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, coeffS_zero]

/-- Step recurrence for `coeffS` at `l + 1` (`1 ≤ m`). -/
theorem coeffS_succ_succ {k m : ℕ} (hm : 1 ≤ m) (l : ℕ) : coeffS k (m + 1) (l + 1) =
      coeffS k m l - 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2 * coeffS k m (l + 1) := by
  rw [coeffS_succ, wirtingerS_succ hm, Polynomial.coeff_add]
  cases l with
  | zero =>
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_zero, zero_sub, coeffS_zero, coeffS_succ]; ring
  | succ r => rw [Polynomial.coeff_X_sub_C_mul, Polynomial.coeff_C_succ, add_zero]; simp

/-- Product formula for `S_{m,0}` (`1 ≤ m`). -/
theorem coeffS_zero_eq_prod {k m : ℕ} (hm : 1 ≤ m) : coeffS k m 0 = 4 ^ (m - 1) *
        ∏ j ∈ Finset.Icc 2 m, (Real.sin (Real.pi / k) ^ 2 - Real.sin (j * Real.pi / k) ^ 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [coeffS_zero, wirtingerP_def, Polynomial.eval_prod]
  have hfac : ∀ j ∈ Finset.Icc 2 (r + 1),
      (Polynomial.X - Polynomial.C (4 * Real.sin (j * Real.pi / k) ^ 2)).eval
        (4 * Real.sin (Real.pi / k) ^ 2) =
      4 * (Real.sin (Real.pi / k) ^ 2 - Real.sin (j * Real.pi / k) ^ 2) := fun j _ ↦ by
    simp; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  congr 2

private lemma sin_sq_sub_sin_sq_neg {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hab : a < b)
    (hbk : b ≤ k / 2) :
    Real.sin (a * Real.pi / k) ^ 2 - Real.sin (b * Real.pi / k) ^ 2 < 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hab_r : (a : ℝ) < b := by exact_mod_cast hab
  have hb_le : (b : ℝ) ≤ (k : ℝ) / 2 := by
    have : (b : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast hbk
    have hh : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self k 2
    exact this.trans hh
  have ha_pos' : 0 < (a : ℝ) * Real.pi / k := div_pos (mul_pos ha_pos Real.pi_pos) hk_pos
  have hlt : (a : ℝ) * Real.pi / k < (b : ℝ) * Real.pi / k :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab_r Real.pi_pos) hk_pos
  have hb_pi2 : (b : ℝ) * Real.pi / k ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hk_pos two_pos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin ((a : ℝ) * Real.pi / k) :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos' (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin ((a : ℝ) * Real.pi / k) < Real.sin ((b : ℝ) * Real.pi / k) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith, hb_pi2⟩ hlt
  nlinarith

/-- Sign of `S_{m,0}` for odd `1 ≤ m ≤ k / 2`: `0 < coeffS k m 0`. -/
theorem coeffS_zero_pos_of_odd {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k / 2) (hodd : Odd m) :
    0 < coeffS k m 0 := by
  have hk2 : 2 ≤ k := by omega
  rw [coeffS_zero_eq_prod hm1]; refine mul_pos (by positivity) ?_
  obtain ⟨t, rfl⟩ := hodd; clear hm1
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc 2 (2 * (t + 1) + 1) =
        insert (2 * t + 3) (insert (2 * t + 2) (Finset.Icc 2 (2 * t + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have h1 := sin_sq_sub_sin_sq_neg (a := 1) (b := 2 * t + 3) hk2 le_rfl (by omega) (by omega)
    have h2 := sin_sq_sub_sin_sq_neg (a := 1) (b := 2 * t + 2) hk2 le_rfl (by omega) (by omega)
    simp only [Nat.cast_one, one_mul] at h1 h2
    exact mul_pos_of_neg_of_neg h1 (mul_neg_of_neg_of_pos h2 (ih (by omega)))

/-- Sign of `S_{m,0}` for even `2 ≤ m ≤ k / 2`: `coeffS k m 0 < 0`. -/
theorem coeffS_zero_neg_of_even {k m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k / 2) (heven : Even m) :
    coeffS k m 0 < 0 := by
  cases m with
  | zero => omega
  | succ r =>
    have hodd : Odd r := Nat.not_even_iff_odd.mp fun hr ↦
      (Nat.even_add_one.mp heven) hr
    have hpos := coeffS_zero_pos_of_odd (k := k) (by omega) (by omega) hodd
    have hneg := sin_sq_sub_sin_sq_neg (a := 1) (b := r + 1) (by omega) le_rfl (by omega) hmk
    simp only [Nat.cast_one, one_mul] at hneg
    rw [coeffS_succ_zero_eq (by omega)]
    exact mul_neg_of_neg_of_pos (by linarith) hpos

end Polynomials

/-! ### Section 4: Higher-Order Discrete Wirtinger Inequalities and Stability -/

section DiscreteWirtinger

private lemma sin_sq_min {k : ℕ} (hk : 1 ≤ k) (ν : Fin k) :
    Real.sin ((min ν.1 (k - ν.1) : ℕ) * Real.pi / k) ^ 2 = Real.sin (ν.1 * Real.pi / k) ^ 2 := by
  rcases le_total ν.1 (k - ν.1) with h | h
  · rw [min_eq_left h]
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [min_eq_right h, Nat.cast_sub ν.isLt.le, sub_mul, sub_div,
      mul_div_cancel_left₀ _ hk0, Real.sin_pi_sub]

private lemma eval_wirtingerQ_eq_zero_of_le {k m : ℕ} (hk : 1 ≤ k) {ν : Fin k}
    (hν0 : 0 < ν.1) (hνm : min ν.1 (k - ν.1) ≤ m) :
    (wirtingerQ k m).eval (4 * Real.sin (ν.1 * Real.pi / k) ^ 2) = 0 := by
  have hd1 : 1 ≤ min ν.1 (k - ν.1) := by have := ν.isLt; omega
  rw [eval_wirtingerQ, ← sin_sq_min hk ν]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hd1, hνm⟩) (sub_self _)

private lemma eval_wirtingerQ_pos_of_lt {k m : ℕ} {ν : Fin k}
    (hν0 : 0 < ν.1) (hmν : m < min ν.1 (k - ν.1)) :
    0 < (wirtingerQ k m).eval (4 * Real.sin (ν.1 * Real.pi / k) ^ 2) := by
  have hk1 : 1 ≤ k := by have := ν.isLt; omega
  have hk2 : 2 ≤ k := by have := ν.isLt; omega
  set d := min ν.1 (k - ν.1)
  have hd_le : d ≤ k / 2 := by have := ν.isLt; omega
  rw [eval_wirtingerQ, ← sin_sq_min hk1 ν]
  refine Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  have hneg := sin_sq_sub_sin_sq_neg hk2 hj1 (lt_of_le_of_lt hjm hmν) hd_le
  linarith

private lemma sum_coeffQ_mul_finL2Sq_eq_fourier {k m : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ) :
    ∑ j ∈ Finset.range (m + 1), coeffQ k m j * finL2Sq (iterCycDiff j z) =
      (k : ℝ) * ∑ ν : Fin k,
        (wirtingerQ k m).eval (4 * Real.sin (ν * Real.pi / k) ^ 2) * ‖fourierCoeff k z ν‖ ^ 2 := by
  have hrew : ∑ j ∈ Finset.range (m + 1), coeffQ k m j * finL2Sq (iterCycDiff j z) =
      (k : ℝ) * ∑ ν : Fin k,
        (∑ j ∈ Finset.range (m + 1), coeffQ k m j * (4 * Real.sin (ν * Real.pi / k) ^ 2) ^ j) *
          ‖fourierCoeff k z ν‖ ^ 2 := by
    have h1 : ∀ j, coeffQ k m j * finL2Sq (iterCycDiff j z) = (k : ℝ) * ∑ ν : Fin k,
        coeffQ k m j * (4 ^ j * Real.sin (ν * Real.pi / k) ^ (2 * j) * ‖fourierCoeff k z ν‖ ^ 2) :=
      fun j ↦ by rw [finL2Sq_iterCycDiff_eq hk, mul_left_comm, Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm 2 j]; ring
  rw [hrew]; congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Polynomial.eval_eq_sum_range' (by rw [natDegree_wirtingerQ]; exact Nat.lt_succ_self m)]; rfl

private lemma eval_wirtingerQ_term_nonneg {k m : ℕ} (hk : 1 ≤ k)
    {z : Fin k → ℂ} (hz : ∑ ν : Fin k, z ν = 0) (ν : Fin k) :
    0 ≤ (wirtingerQ k m).eval (4 * Real.sin (ν * Real.pi / k) ^ 2) *
      ‖fourierCoeff k z ν‖ ^ 2 := by
  by_cases hν0 : ν.1 = 0
  · rw [show ν = ⟨0, hk⟩ from Fin.ext hν0, (sum_eq_zero_iff_fourierCoeff_zero hk z).mp hz]; simp
  · rcases le_or_gt (min ν.1 (k - ν.1)) m with hle | hlt
    · rw [eval_wirtingerQ_eq_zero_of_le hk (Nat.pos_of_ne_zero hν0) hle, zero_mul]
    · exact mul_nonneg (eval_wirtingerQ_pos_of_lt (Nat.pos_of_ne_zero hν0) hlt).le (sq_nonneg _)

/-- Higher-order discrete Wirtinger inequality (`1 ≤ k`, zero-sum `z`; for `m ≥ k / 2` every
spectral weight vanishes). -/
theorem discrete_wirtinger_Q {k m : ℕ} (hk : 1 ≤ k) {z : Fin k → ℂ} (hz : ∑ ν : Fin k, z ν = 0) :
    0 ≤ ∑ j ∈ Finset.range (m + 1), coeffQ k m j * finL2Sq (iterCycDiff j z) := by
  rw [sum_coeffQ_mul_finL2Sq_eq_fourier hk]
  exact mul_nonneg (Nat.cast_nonneg k)
    (Finset.sum_nonneg fun ν _ ↦ eval_wirtingerQ_term_nonneg hk hz ν)

/-- Equality characterization for `discrete_wirtinger_Q`: equality holds iff
`fourierCoeff k z ν = 0` for all `ν : Fin k` with `m < ν.1 < k - m`. -/
theorem discrete_wirtinger_Q_eq_iff {k m : ℕ} (hk : 1 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ ν : Fin k, z ν = 0) :
    ∑ j ∈ Finset.range (m + 1), coeffQ k m j * finL2Sq (iterCycDiff j z) = 0 ↔
      ∀ ν : Fin k, m < ν.1 → ν.1 < k - m → fourierCoeff k z ν = 0 := by
  have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_coeffQ_mul_finL2Sq_eq_fourier hk, mul_eq_zero, or_iff_right hk_pos,
    Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ eval_wirtingerQ_term_nonneg hk hz ν]
  refine ⟨fun h ν hml hmr ↦ ?_, fun h ν _ ↦ ?_⟩
  · have hev := eval_wirtingerQ_pos_of_lt (by omega : 0 < ν.1) (by omega : m < min ν.1 (k - ν.1))
    have ht := h ν (Finset.mem_univ ν)
    rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at ht
    exact ht.resolve_left hev.ne'
  · by_cases hν0 : ν.1 = 0
    · rw [show ν = ⟨0, hk⟩ from Fin.ext hν0, (sum_eq_zero_iff_fourierCoeff_zero hk z).mp hz]; simp
    · rcases le_or_gt (min ν.1 (k - ν.1)) m with hle | hlt
      · rw [eval_wirtingerQ_eq_zero_of_le hk (Nat.pos_of_ne_zero hν0) hle, zero_mul]
      · have h1 : m < ν.1 := lt_of_lt_of_le hlt (min_le_left _ _)
        have h2 : ν.1 < k - m := by have := ν.isLt; omega
        rw [h ν h1 h2, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Algebraic rearrangement between `coeffLambda` differences and `coeffQ` (`1 ≤ m`). -/
theorem sum_coeffLambda_eq_sum_coeffQ {k m : ℕ} (hm : 1 ≤ m) (z : Fin k → ℂ) :
    ∑ j ∈ Finset.range m, coeffLambda k m j *
        (finL2Sq (iterCycDiff (j + 1) z) -
          4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq (iterCycDiff j z)) =
      ∑ j ∈ Finset.range (m + 1), coeffQ k m j * finL2Sq (iterCycDiff j z) := by
  set a : ℝ := 4 * Real.sin (Real.pi / k) ^ 2
  have hsub : ∑ j ∈ Finset.range m, a * coeffLambda k m j * finL2Sq (iterCycDiff j z) =
      a * coeffLambda k m 0 * finL2Sq (iterCycDiff 0 z) +
        ∑ j ∈ Finset.range m, a * coeffLambda k m (j + 1) * finL2Sq (iterCycDiff (j + 1) z) := by
    have h1 : ∑ j ∈ Finset.range (m + 1), a * coeffLambda k m j * finL2Sq (iterCycDiff j z) =
        ∑ j ∈ Finset.range m, a * coeffLambda k m j * finL2Sq (iterCycDiff j z) := by
      rw [Finset.sum_range_succ, coeffLambda_eq_zero_of_le hm le_rfl, mul_zero, zero_mul, add_zero]
    rw [← h1, Finset.sum_range_succ', add_comm]
  rw [Finset.sum_range_succ' _ m, coeffQ_zero_eq_coeffLambda hm]
  simp_rw [coeffQ_succ_eq_coeffLambda hm, sub_mul, Finset.sum_sub_distrib, mul_sub,
    Finset.sum_sub_distrib]
  have heq : ∑ j ∈ Finset.range m, coeffLambda k m j * (a * finL2Sq (iterCycDiff j z)) =
      ∑ j ∈ Finset.range m, a * coeffLambda k m j * finL2Sq (iterCycDiff j z) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, hsub]; ring

/-- `λ`-coefficient form of the higher-order discrete Wirtinger inequality (`1 ≤ m`, `1 ≤ k`). -/
theorem discrete_wirtinger_lambda {k m : ℕ} (hm1 : 1 ≤ m) (hk : 1 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ ν : Fin k, z ν = 0) :
    0 ≤ ∑ j ∈ Finset.range m, coeffLambda k m j *
      (finL2Sq (iterCycDiff (j + 1) z) -
        4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq (iterCycDiff j z)) := by
  rw [sum_coeffLambda_eq_sum_coeffQ hm1 z]; exact discrete_wirtinger_Q hk hz

private lemma finL2Sq_cycShiftRight_iterCycDiff_add_smul {k : ℕ} (l : ℕ) (z : Fin k → ℂ) :
    let a : ℝ := 4 * Real.sin (Real.pi / k) ^ 2
    finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
        (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) =
      (finL2Sq (iterCycDiff (l + 2) z) - a * finL2Sq (iterCycDiff (l + 1) z)) -
        a * (finL2Sq (iterCycDiff (l + 1) z) - a * finL2Sq (iterCycDiff l z)) := by
  intro a; set w : Fin k → ℂ := iterCycDiff l z
  have ha_coe : (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) = (a : ℂ) := by
    simp only [a, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  have hw1 : iterCycDiff (l + 1) z = cycDiff w := by rw [iterCycDiff_succ]
  have hw2 : iterCycDiff (l + 2) z = iterCycDiff 2 w := by
    rw [iterCycDiff_succ, hw1, iterCycDiff_succ, iterCycDiff_succ, iterCycDiff_zero]
  rw [ha_coe, hw2, hw1, finL2Sq_add, finL2Sq_cycShiftRight, finL2Sq_smul, finInner_smul_right,
    finInner_cycShiftRight_iterCycDiff_two w, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hre : (star (a : ℂ) * -(finL2Sq (cycDiff w) : ℂ)).re = -a * finL2Sq (cycDiff w) := by
    rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; ring
  rw [hre]; ring

/-- Algebraic identity equating the `S_{m,l}` quadratic form to the `Q_m` quadratic form
(`1 ≤ m`). -/
theorem sum_coeffS_eq_sum_coeffQ {k m : ℕ} (hm : 1 ≤ m) (z : Fin k → ℂ) :
    coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
      ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
          (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) =
      ∑ j ∈ Finset.range (m + 1), coeffQ k m j * finL2Sq (iterCycDiff j z) := by
  set a : ℝ := 4 * Real.sin (Real.pi / k) ^ 2
  let J : ℕ → ℝ := fun l ↦ finL2Sq (iterCycDiff (l + 1) z) - a * finL2Sq (iterCycDiff l z)
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hJ0 : finL2Sq (cycDiff z) - a * finL2Sq z = J 0 := by
    simp [J, iterCycDiff_succ]
  have hI : ∀ l, finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
        (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) =
      J (l + 1) - a * J l := fun l ↦ finL2Sq_cycShiftRight_iterCycDiff_add_smul l z
  rw [hJ0]
  simp_rw [hI, mul_sub, Finset.sum_sub_distrib]
  have hr : Finset.range m = Finset.range ((m - 1) + 1) := congrArg Finset.range hm_eq.symm
  have hfirst : coeffS k m 0 * J 0 + ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) * J (l + 1) =
      ∑ l ∈ Finset.range m, coeffS k m l * J l := by
    rw [hr, Finset.sum_range_succ']
    ring
  have hsecond : ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) * (a * J l) =
      ∑ l ∈ Finset.range m, a * coeffS k m (l + 1) * J l := by
    rw [hr, Finset.sum_range_succ, Nat.sub_add_cancel hm, coeffS_eq_zero_of_le hm le_rfl,
      mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← add_sub_assoc, hfirst, hsecond, ← Finset.sum_sub_distrib,
    ← sum_coeffLambda_eq_sum_coeffQ hm z]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [coeffLambda_eq_coeffS k m l]; dsimp only [J, a]; ring

/-- `S`-polynomial form of the higher-order discrete Wirtinger inequality (`1 ≤ m`, `1 ≤ k`). -/
theorem discrete_wirtinger_S {k m : ℕ} (hm1 : 1 ≤ m) (hk : 1 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ ν : Fin k, z ν = 0) :
    0 ≤ coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
      ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
          (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) := by
  rw [sum_coeffS_eq_sum_coeffQ hm1 z]; exact discrete_wirtinger_Q hk hz

/-- Equality characterization for `discrete_wirtinger_S`: equality holds iff
`fourierCoeff k z ν = 0` for all `ν : Fin k` with `m < ν.1 < k - m`. -/
theorem discrete_wirtinger_S_eq_iff {k m : ℕ} (hm1 : 1 ≤ m) (hk : 1 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ ν : Fin k, z ν = 0) :
    coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
        ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) = 0 ↔
      ∀ ν : Fin k, m < ν.1 → ν.1 < k - m → fourierCoeff k z ν = 0 := by
  rw [sum_coeffS_eq_sum_coeffQ hm1 z]; exact discrete_wirtinger_Q_eq_iff hk hz

private lemma four_mul_sin_sq_succ_pos {k m : ℕ} (hm : m + 1 ≤ k / 2) :
    0 < 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast hm
    have hh : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self k 2
    exact this.trans hh
  have h1 : 0 < ((m + 1 : ℕ) : ℝ) * Real.pi / k := div_pos (mul_pos hm_pos Real.pi_pos) hk_pos
  have h2 : ((m + 1 : ℕ) : ℝ) * Real.pi / k ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hk_pos two_pos]; nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  positivity

private lemma eq_inv_mul_iff_sub_eq_zero {b L R : ℝ} (hb : 0 < b) :
    L = b⁻¹ * R ↔ R - b * L = 0 := by
  rw [sub_eq_zero]
  exact ⟨fun h ↦ by rw [h, mul_inv_cancel_left₀ hb.ne'],
    fun h ↦ by rw [h, inv_mul_cancel_left₀ hb.ne']⟩

private lemma sum_coeffQ_succ_eq_sub {k m : ℕ} (z : Fin k → ℂ) :
    ∑ j ∈ Finset.range (m + 2), coeffQ k (m + 1) j * finL2Sq (iterCycDiff j z) =
      (∑ l ∈ Finset.range (m + 1), coeffQ k m l * finL2Sq (iterCycDiff (l + 1) z)) -
        4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2 *
          ∑ l ∈ Finset.range (m + 1), coeffQ k m l * finL2Sq (iterCycDiff l z) := by
  set b : ℝ := 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2
  have hsub : ∑ l ∈ Finset.range (m + 1), b * coeffQ k m l * finL2Sq (iterCycDiff l z) =
      b * coeffQ k m 0 * finL2Sq (iterCycDiff 0 z) +
        ∑ l ∈ Finset.range (m + 1), b * coeffQ k m (l + 1) * finL2Sq (iterCycDiff (l + 1) z) := by
    have h1 : ∑ l ∈ Finset.range (m + 2), b * coeffQ k m l * finL2Sq (iterCycDiff l z) =
        ∑ l ∈ Finset.range (m + 1), b * coeffQ k m l * finL2Sq (iterCycDiff l z) := by
      rw [Finset.sum_range_succ, coeffQ_eq_zero_of_lt (Nat.lt_succ_self m),
        mul_zero, zero_mul, add_zero]
    rw [← h1, Finset.sum_range_succ', add_comm]
  rw [Finset.sum_range_succ' _ (m + 1), coeffQ_succ_zero]
  simp_rw [coeffQ_succ_succ, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
  rw [hsub]; ring

/-- Stability inequality for the `Q_m` discrete Wirtinger inequality (`1 ≤ k`, `m + 1 ≤ k / 2`). -/
theorem discrete_wirtinger_Q_stab {k m : ℕ} (hk : 1 ≤ k) (hm : m + 1 ≤ k / 2) {z : Fin k → ℂ}
    (hz : ∑ ν : Fin k, z ν = 0) :
    ∑ l ∈ Finset.range (m + 1), coeffQ k m l * finL2Sq (iterCycDiff l z) ≤
      (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)⁻¹ *
        ∑ l ∈ Finset.range (m + 1), coeffQ k m l * finL2Sq (iterCycDiff (l + 1) z) := by
  have hb := four_mul_sin_sq_succ_pos hm
  have hQ := discrete_wirtinger_Q (m := m + 1) hk hz
  rw [sum_coeffQ_succ_eq_sub] at hQ
  rw [le_inv_mul_iff₀ hb, mul_comm]; linarith

/-- Equality characterization for `discrete_wirtinger_Q_stab`: equality holds iff
`fourierCoeff k z ν = 0` for all `ν : Fin k` with `m + 1 < ν.1 < k - (m + 1)`. -/
theorem discrete_wirtinger_Q_stab_eq_iff {k m : ℕ} (hk : 1 ≤ k) (hm : m + 1 ≤ k / 2)
    {z : Fin k → ℂ} (hz : ∑ ν : Fin k, z ν = 0) :
    ∑ l ∈ Finset.range (m + 1), coeffQ k m l * finL2Sq (iterCycDiff l z) =
        (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)⁻¹ *
          ∑ l ∈ Finset.range (m + 1), coeffQ k m l * finL2Sq (iterCycDiff (l + 1) z) ↔
      ∀ ν : Fin k, m + 1 < ν.1 → ν.1 < k - (m + 1) → fourierCoeff k z ν = 0 := by
  rw [eq_inv_mul_iff_sub_eq_zero (four_mul_sin_sq_succ_pos hm), ← sum_coeffQ_succ_eq_sub]
  exact discrete_wirtinger_Q_eq_iff (m := m + 1) hk hz

/-- Algebraic difference identity behind `discrete_wirtinger_S_stab` (`1 ≤ m`). -/
theorem discrete_wirtinger_S_stab_diff {k m : ℕ} (hm1 : 1 ≤ m) (z : Fin k → ℂ) :
    (4 * Real.sin (Real.pi / k) ^ 2 * coeffS k m 0 *
        (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
      ∑ l ∈ Finset.range m, coeffS k m l *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
          (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z)) -
      4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2 *
        (coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
          ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
            finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
              (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z)) =
      coeffS k (m + 1) 0 *
          (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
        ∑ l ∈ Finset.range m, coeffS k (m + 1) (l + 1) *
          finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) := by
  set a : ℝ := 4 * Real.sin (Real.pi / k) ^ 2
  set b : ℝ := 4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2
  set J0 : ℝ := finL2Sq (cycDiff z) - a * finL2Sq z
  set I : ℕ → ℝ := fun l ↦
    finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
      (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z)
  have hpad : ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) * I l =
      ∑ l ∈ Finset.range m, coeffS k m (l + 1) * I l := by
    conv_rhs => rw [← Nat.sub_add_cancel hm1, Finset.sum_range_succ, Nat.sub_add_cancel hm1,
      coeffS_eq_zero_of_le hm1 le_rfl, zero_mul, add_zero]
  rw [hpad, mul_add, Finset.mul_sum, coeffS_succ_zero_eq hm1]
  have hsum : (∑ l ∈ Finset.range m, coeffS k m l * I l) -
      ∑ l ∈ Finset.range m, b * (coeffS k m (l + 1) * I l) =
      ∑ l ∈ Finset.range m, coeffS k (m + 1) (l + 1) * I l := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [coeffS_succ_succ hm1 l]; ring
  have h0 : a * coeffS k m 0 * J0 - b * (coeffS k m 0 * J0) = (a - b) * coeffS k m 0 * J0 := by ring
  dsimp only [a, b, J0, I] at hsum h0 ⊢
  linarith

/-- Stability inequality for the `S`-polynomial discrete Wirtinger inequality
(`1 ≤ m`, `m + 1 ≤ k / 2`). -/
theorem discrete_wirtinger_S_stab {k m : ℕ} (hm1 : 1 ≤ m) (hm : m + 1 ≤ k / 2)
    {z : Fin k → ℂ} (hz : ∑ ν : Fin k, z ν = 0) :
    coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
        ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) ≤
      (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)⁻¹ *
        (4 * Real.sin (Real.pi / k) ^ 2 * coeffS k m 0 *
            (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
          ∑ l ∈ Finset.range m, coeffS k m l *
            finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
              (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z)) := by
  have hb := four_mul_sin_sq_succ_pos hm
  have hS := discrete_wirtinger_S (m := m + 1) (by omega) (by omega) hz
  rw [show (m + 1) - 1 = m from rfl, ← discrete_wirtinger_S_stab_diff hm1 z] at hS
  rw [le_inv_mul_iff₀ hb, mul_comm]; linarith

/-- Equality characterization for `discrete_wirtinger_S_stab`: equality holds iff
`fourierCoeff k z ν = 0` for all `ν : Fin k` with `m + 1 < ν.1 < k - (m + 1)`. -/
theorem discrete_wirtinger_S_stab_eq_iff {k m : ℕ} (hm1 : 1 ≤ m) (hm : m + 1 ≤ k / 2)
    {z : Fin k → ℂ} (hz : ∑ ν : Fin k, z ν = 0) :
    coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
          ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
            finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
              (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) =
        (4 * Real.sin ((m + 1 : ℕ) * Real.pi / k) ^ 2)⁻¹ *
          (4 * Real.sin (Real.pi / k) ^ 2 * coeffS k m 0 *
              (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
            ∑ l ∈ Finset.range m, coeffS k m l *
              finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
                (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z)) ↔
      ∀ ν : Fin k, m + 1 < ν.1 → ν.1 < k - (m + 1) → fourierCoeff k z ν = 0 := by
  rw [eq_inv_mul_iff_sub_eq_zero (four_mul_sin_sq_succ_pos hm),
    discrete_wirtinger_S_stab_diff hm1 z, show Finset.range m = Finset.range ((m + 1) - 1) from rfl]
  exact discrete_wirtinger_S_eq_iff (m := m + 1) (by omega) (by omega) hz

end DiscreteWirtinger

/-! ### Section 5: Trigonometric Autocorrelation Rigidity and Concrete Witnesses -/

section RigidityAndWitnesses

private lemma autoCorr_neg_symm (m : ℕ) (a : ℤ → ℂ)
    (h : ∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
      (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) = 0) :
    ∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
      (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a (-p) * star (a (-(p - n))) else 0) = 0 := by
  intro n hn
  conv_rhs => rw [← h (-n) (neg_ne_zero.mpr hn)]
  refine Finset.sum_bij (fun p _ ↦ -p) (fun p hp ↦ ?_) (fun _ _ _ _ h' ↦ neg_inj.mp h')
    (fun q hq ↦ ⟨-q, ?_, neg_neg q⟩) (fun p _ ↦ ?_)
  · simp only [Finset.mem_erase, Finset.mem_Icc] at hp ⊢
    exact ⟨neg_ne_zero.mpr hp.1, by omega, by omega⟩
  · simp only [Finset.mem_erase, Finset.mem_Icc] at hq ⊢
    exact ⟨neg_ne_zero.mpr hq.1, by omega, by omega⟩
  · simp only [show -p - -n = -(p - n) by ring, neg_ne_zero, abs_neg]

private lemma autoCorr_step_of_neg_eq_zero (m : ℕ) (a : ℤ → ℂ)
    (ih : ∀ f : ℤ → ℂ, (∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
        (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then f p * star (f (p - n)) else 0) = 0) →
      {p : ℤ | p ≠ 0 ∧ |p| ≤ (m : ℤ) ∧ f p ≠ 0}.Subsingleton)
    (h : ∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ)).erase 0,
      (if p - n ≠ 0 ∧ |p - n| ≤ ((m + 1 : ℕ) : ℤ) then a p * star (a (p - n)) else 0) = 0)
    (hneg : a (-((m + 1 : ℕ) : ℤ)) = 0) :
    {p : ℤ | p ≠ 0 ∧ |p| ≤ ((m + 1 : ℕ) : ℤ) ∧ a p ≠ 0}.Subsingleton := by
  set M : ℤ := ((m + 1 : ℕ) : ℤ)
  by_cases hpos : a M = 0
  · have hm_h : ∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
        (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) = 0 := by
      intro n hn
      have hsub : (Finset.Icc (-(m : ℤ)) m).erase 0 ⊆ (Finset.Icc (-M) M).erase 0 := fun p hp ↦ by
        simp only [Finset.mem_erase, Finset.mem_Icc] at hp ⊢; exact ⟨hp.1, by omega, by omega⟩
      have hcongr : ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
            (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) =
          ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
            (if p - n ≠ 0 ∧ |p - n| ≤ M then a p * star (a (p - n)) else 0) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h1 : p - n ≠ 0
        · by_cases hml : |p - n| ≤ (m : ℤ)
          · have hMl : |p - n| ≤ M := by simp only [abs_le] at hml ⊢; omega
            simp [h1, hml, hMl]
          · by_cases hMl : |p - n| ≤ M
            · simp only [abs_le, not_and, not_le] at hml hMl
              rcases (by omega : p - n = M ∨ p - n = -M) with he | he <;>
                simp [he, hpos, hneg]
            · simp [hml, hMl]
        · simp [h1]
      rw [hcongr]
      have hdiff : ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
            (if p - n ≠ 0 ∧ |p - n| ≤ M then a p * star (a (p - n)) else 0) =
          ∑ p ∈ (Finset.Icc (-M) M).erase 0,
            (if p - n ≠ 0 ∧ |p - n| ≤ M then a p * star (a (p - n)) else 0) := by
        refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_Icc, not_and, not_le] at hp hnot
        rcases (by omega : p = M ∨ p = -M) with rfl | rfl <;> simp [hpos, hneg]
      rw [hdiff]; exact h n hn
    have hsub := ih a hm_h
    intro x hx y hy; simp only [Set.mem_ofPred_eq] at hx hy
    have hmem : ∀ z : ℤ, z ≠ 0 ∧ |z| ≤ M ∧ a z ≠ 0 →
        z ∈ {p : ℤ | p ≠ 0 ∧ |p| ≤ (m : ℤ) ∧ a p ≠ 0} := fun z hz ↦ by
      refine ⟨hz.1, ?_, hz.2.2⟩
      have h1 : z ≠ M := fun he ↦ hz.2.2 (he ▸ hpos)
      have h2 : z ≠ -M := fun he ↦ hz.2.2 (he ▸ hneg)
      have hza : -M ≤ z ∧ z ≤ M := abs_le.mp hz.2.1
      exact abs_le.mpr ⟨by omega, by omega⟩
    exact hsub (hmem x hx) (hmem y hy)
  · have hvanish : ∀ d : ℕ, d < 2 * (m + 1) → -M + (d : ℤ) ≠ 0 → a (-M + (d : ℤ)) = 0 := by
      intro d; induction d using Nat.strong_induction_on with
      | _ d ihd =>
        intro hd hq0
        rcases Nat.eq_zero_or_pos d with rfl | _
        · simpa using hneg
        · set q : ℤ := -M + (d : ℤ); set n : ℤ := M - q
          have hsum := h n (by omega)
          have hcol : ∑ p ∈ (Finset.Icc (-M) M).erase 0,
                (if p - n ≠ 0 ∧ |p - n| ≤ M then a p * star (a (p - n)) else 0) =
              a M * star (a q) := by
            rw [Finset.sum_eq_single M]
            · have hqle : |q| ≤ M := abs_le.mpr ⟨by omega, by omega⟩
              simp [show M - n = q by omega, hq0, hqle]
            · intro p hp hpM; simp only [Finset.mem_erase, Finset.mem_Icc] at hp
              by_cases hc : p - n ≠ 0 ∧ |p - n| ≤ M
              · have hpa : -M ≤ p - n ∧ p - n ≤ M := abs_le.mp hc.2
                set d' : ℕ := (p - n + M).toNat
                have ha0 := ihd d' (by omega) (by omega) (by omega)
                rw [show -M + (d' : ℤ) = p - n by omega] at ha0; simp [hc, ha0]
              · simp [hc]
            · intro hm'; exfalso; simp only [Finset.mem_erase, Finset.mem_Icc] at hm'; omega
          rw [hcol, mul_eq_zero] at hsum; exact star_eq_zero.mp (hsum.resolve_left hpos)
    intro x hx y hy; simp only [Set.mem_ofPred_eq] at hx hy
    have hM : ∀ z : ℤ, z ≠ 0 ∧ |z| ≤ M ∧ a z ≠ 0 → z = M := fun z hz ↦ by
      by_contra hne
      have hza : -M ≤ z ∧ z ≤ M := abs_le.mp hz.2.1
      set d : ℕ := (z + M).toNat
      exact hz.2.2 ((by omega : -M + (d : ℤ) = z) ▸ hvanish d (by omega) (by omega))
    exact (hM x hx).trans (hM y hy).symm

/-- Trigonometric autocorrelation rigidity lemma: if `a : ℤ → ℂ` satisfies vanishing off-diagonal
autocorrelations on `{p : ℤ | 0 < |p| ≤ m}`, then at most one `a p` is nonzero in that range. -/
theorem autocorrelation_eq_zero_at_most_one_nonzero (m : ℕ) (a : ℤ → ℂ)
    (h : ∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
      (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) = 0) :
    {p : ℤ | p ≠ 0 ∧ |p| ≤ (m : ℤ) ∧ a p ≠ 0}.Subsingleton := by
  induction m generalizing a with
  | zero =>
    intro x hx _ _; exfalso
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, abs_nonpos_iff] at hx
    exact hx.1 hx.2.1
  | succ m ih =>
    set M : ℤ := ((m + 1 : ℕ) : ℤ)
    have h2M := h (2 * M) (by omega)
    have hcol : ∑ p ∈ (Finset.Icc (-M) M).erase 0,
          (if p - 2 * M ≠ 0 ∧ |p - 2 * M| ≤ M then a p * star (a (p - 2 * M)) else 0) =
        a M * star (a (-M)) := by
      rw [Finset.sum_eq_single M]
      · have hM0 : (-M) ≠ 0 := by omega
        have hMpos : 0 ≤ M := by omega
        simp [show M - 2 * M = -M by omega, hM0, abs_of_nonneg hMpos]
      · intro p hp hpM; simp only [Finset.mem_erase, Finset.mem_Icc] at hp
        have hnot : ¬(p - 2 * M ≠ 0 ∧ |p - 2 * M| ≤ M) := by
          intro h'; have := abs_le.mp h'.2; omega
        simp [hnot]
      · intro hm'; exfalso; simp only [Finset.mem_erase, Finset.mem_Icc] at hm'; omega
    rw [hcol, mul_eq_zero] at h2M
    rcases h2M with haM | haNegM
    · have hsub := autoCorr_step_of_neg_eq_zero m (fun p ↦ a (-p)) ih
        (autoCorr_neg_symm (m + 1) a h)
        (show (fun p ↦ a (-p)) (-M) = 0 by dsimp; rw [neg_neg]; exact haM)
      intro x hx y hy; simp only [Set.mem_ofPred_eq] at hx hy
      exact neg_inj.mp (hsub ⟨neg_ne_zero.mpr hx.1, by rw [abs_neg]; exact hx.2.1,
          by simpa using hx.2.2⟩
        ⟨neg_ne_zero.mpr hy.1, by rw [abs_neg]; exact hy.2.1, by simpa using hy.2.2⟩)
    · exact autoCorr_step_of_neg_eq_zero m a ih h (star_eq_zero.mp haNegM)

/-- Explicit nontrivial zero-sum strict-inequality witness `regularKgon 6 3` in `Fin 6 → ℂ`. -/
noncomputable def witnessSixStrict : Fin 6 → ℂ := regularKgon 6 3

/-- Definitional unfolding of `DiscreteFourier.witnessSixStrict`. -/
theorem witnessSixStrict_def : witnessSixStrict = regularKgon 6 3 := rfl

@[simp, grind =]
theorem witnessSixStrict_apply (j : Fin 6) : witnessSixStrict j = omega 6 (3 * j.1) := rfl

/-- `witnessSixStrict` is nonzero. -/
theorem witnessSixStrict_ne_zero : witnessSixStrict ≠ 0 :=
  fun hz ↦ by have h0 := congr_fun hz 0; simp [witnessSixStrict_apply] at h0

/-- `witnessSixStrict` has zero sum over `Fin 6`. -/
theorem sum_witnessSixStrict : ∑ j : Fin 6, witnessSixStrict j = 0 := by
  rw [sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 6)]
  simpa [witnessSixStrict_def] using
    fourierCoeff_regularKgon (by decide : 1 ≤ 6) (3 : Fin 6) (0 : Fin 6)

/-- Strict inequality in `discrete_wirtinger_S` at `k = 6, m = 2` on `witnessSixStrict`. -/
theorem discrete_wirtinger_S_witnessSixStrict_strict :
    0 < coeffS 6 2 0 * (finL2Sq (cycDiff witnessSixStrict) -
        4 * Real.sin (Real.pi / 6) ^ 2 * finL2Sq witnessSixStrict) +
      ∑ l ∈ Finset.range (2 - 1), coeffS 6 2 (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) witnessSixStrict) +
          (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • iterCycDiff l witnessSixStrict) := by
  have hle := discrete_wirtinger_S (k := 6) (m := 2) (by decide) (by decide) sum_witnessSixStrict
  have heq := discrete_wirtinger_S_eq_iff (k := 6) (m := 2) (by decide) (by decide)
    sum_witnessSixStrict
  refine lt_of_le_of_ne hle (Ne.symm (heq.not.mpr ?_))
  intro hfor
  have h3 := hfor (3 : Fin 6) (by decide) (by decide)
  have hfc := fourierCoeff_regularKgon (by decide : 1 ≤ 6) (3 : Fin 6) (3 : Fin 6)
  simp only [witnessSixStrict_def, ite_true] at h3 hfc; exact one_ne_zero (hfc.symm.trans h3)

/-- Strict inequality in `discrete_wirtinger_S_stab` at `k = 6, m = 1` on `witnessSixStrict`. -/
theorem discrete_wirtinger_S_stab_witnessSixStrict_strict :
    coeffS 6 1 0 * (finL2Sq (cycDiff witnessSixStrict) -
        4 * Real.sin (Real.pi / 6) ^ 2 * finL2Sq witnessSixStrict) +
      ∑ l ∈ Finset.range (1 - 1), coeffS 6 1 (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) witnessSixStrict) +
          (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • iterCycDiff l witnessSixStrict) <
      (4 * Real.sin ((1 + 1 : ℕ) * Real.pi / 6) ^ 2)⁻¹ *
        (4 * Real.sin (Real.pi / 6) ^ 2 * coeffS 6 1 0 *
            (finL2Sq (cycDiff witnessSixStrict) -
              4 * Real.sin (Real.pi / 6) ^ 2 * finL2Sq witnessSixStrict) +
          ∑ l ∈ Finset.range 1, coeffS 6 1 l *
            finL2Sq (cycShiftRight (iterCycDiff (l + 2) witnessSixStrict) +
              (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • iterCycDiff l witnessSixStrict)) := by
  have hle := discrete_wirtinger_S_stab (k := 6) (m := 1) (by decide) (by decide)
    sum_witnessSixStrict
  have heq := discrete_wirtinger_S_stab_eq_iff (k := 6) (m := 1) (by decide) (by decide)
    sum_witnessSixStrict
  refine lt_of_le_of_ne hle (heq.not.mpr ?_)
  intro hfor
  have h3 := hfor (3 : Fin 6) (by decide) (by decide)
  have hfc := fourierCoeff_regularKgon (by decide : 1 ≤ 6) (3 : Fin 6) (3 : Fin 6)
  simp only [witnessSixStrict_def, ite_true] at h3 hfc; exact one_ne_zero (hfc.symm.trans h3)

/-- Explicit nontrivial zero-sum strict witness `regularKgon 8 4` in `Fin 8 → ℂ` for
`discrete_wirtinger_S_stab` at `m = 2`. -/
noncomputable def witnessEightStrict : Fin 8 → ℂ := regularKgon 8 4

/-- Definitional unfolding of `DiscreteFourier.witnessEightStrict`. -/
theorem witnessEightStrict_def : witnessEightStrict = regularKgon 8 4 := rfl

@[simp, grind =]
theorem witnessEightStrict_apply (j : Fin 8) : witnessEightStrict j = omega 8 (4 * j.1) := rfl

/-- `witnessEightStrict` is nonzero. -/
theorem witnessEightStrict_ne_zero : witnessEightStrict ≠ 0 :=
  fun hz ↦ by have h0 := congr_fun hz 0; simp [witnessEightStrict_apply] at h0

/-- `witnessEightStrict` has zero sum over `Fin 8`. -/
theorem sum_witnessEightStrict : ∑ j : Fin 8, witnessEightStrict j = 0 := by
  rw [sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 8)]
  simpa [witnessEightStrict_def] using
    fourierCoeff_regularKgon (by decide : 1 ≤ 8) (4 : Fin 8) (0 : Fin 8)

/-- Strict inequality in `discrete_wirtinger_S_stab` at `k = 8, m = 2` on `witnessEightStrict`. -/
theorem discrete_wirtinger_S_stab_witnessEightStrict_strict :
    coeffS 8 2 0 * (finL2Sq (cycDiff witnessEightStrict) -
        4 * Real.sin (Real.pi / 8) ^ 2 * finL2Sq witnessEightStrict) +
      ∑ l ∈ Finset.range (2 - 1), coeffS 8 2 (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) witnessEightStrict) +
          (4 * Real.sin (Real.pi / 8) ^ 2 : ℂ) • iterCycDiff l witnessEightStrict) <
      (4 * Real.sin ((2 + 1 : ℕ) * Real.pi / 8) ^ 2)⁻¹ *
        (4 * Real.sin (Real.pi / 8) ^ 2 * coeffS 8 2 0 *
            (finL2Sq (cycDiff witnessEightStrict) -
              4 * Real.sin (Real.pi / 8) ^ 2 * finL2Sq witnessEightStrict) +
          ∑ l ∈ Finset.range 2, coeffS 8 2 l *
            finL2Sq (cycShiftRight (iterCycDiff (l + 2) witnessEightStrict) +
              (4 * Real.sin (Real.pi / 8) ^ 2 : ℂ) • iterCycDiff l witnessEightStrict)) := by
  have hle := discrete_wirtinger_S_stab (k := 8) (m := 2) (by decide) (by decide)
    sum_witnessEightStrict
  have heq := discrete_wirtinger_S_stab_eq_iff (k := 8) (m := 2) (by decide) (by decide)
    sum_witnessEightStrict
  refine lt_of_le_of_ne hle (heq.not.mpr ?_)
  intro hfor
  have h4 := hfor (4 : Fin 8) (by decide) (by decide)
  have hfc := fourierCoeff_regularKgon (by decide : 1 ≤ 8) (4 : Fin 8) (4 : Fin 8)
  simp only [witnessEightStrict_def, ite_true] at h4 hfc; exact one_ne_zero (hfc.symm.trans h4)

/-- Multi-mode equality witness `regularKgon 6 1 + (2 : ℂ) • regularKgon 6 2` saturating
`m = 2` on `Fin 6 → ℂ`. -/
noncomputable def witnessSixEq : Fin 6 → ℂ := regularKgon 6 1 + (2 : ℂ) • regularKgon 6 2

/-- Definitional unfolding of `DiscreteFourier.witnessSixEq`. -/
theorem witnessSixEq_def : witnessSixEq = regularKgon 6 1 + (2 : ℂ) • regularKgon 6 2 := rfl

@[simp, grind =]
theorem witnessSixEq_apply (j : Fin 6) :
    witnessSixEq j = omega 6 (1 * j.1) + 2 * omega 6 (2 * j.1) := rfl

/-- `witnessSixEq` is nonzero. -/
theorem witnessSixEq_ne_zero : witnessSixEq ≠ 0 := fun hz ↦ by
  have h0 := congr_fun hz 0; simp only [witnessSixEq_apply, Pi.zero_apply] at h0; norm_num at h0

/-- `witnessSixEq` has zero sum over `Fin 6`. -/
theorem sum_witnessSixEq : ∑ j : Fin 6, witnessSixEq j = 0 := by
  rw [sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 6), witnessSixEq_def, fourierCoeff_add,
    fourierCoeff_smul]
  have h1 : fourierCoeff 6 (regularKgon 6 1) ⟨0, by decide⟩ = 0 := by
    simpa using fourierCoeff_regularKgon (by decide : 1 ≤ 6) (1 : Fin 6) (0 : Fin 6)
  have h2 : fourierCoeff 6 (regularKgon 6 2) ⟨0, by decide⟩ = 0 := by
    simpa using fourierCoeff_regularKgon (by decide : 1 ≤ 6) (2 : Fin 6) (0 : Fin 6)
  rw [h1, h2]; simp

/-- `witnessSixEq` saturates equality in `discrete_wirtinger_Q` for `k = 6, m = 2`. -/
theorem discrete_wirtinger_Q_witnessSixEq_eq_zero :
    ∑ j ∈ Finset.range (2 + 1), coeffQ 6 2 j * finL2Sq (iterCycDiff j witnessSixEq) = 0 := by
  rw [discrete_wirtinger_Q_eq_iff (by decide : 1 ≤ 6) sum_witnessSixEq]
  intro ν _ _
  have hν : ν = (3 : Fin 6) := by ext; omega
  subst hν
  rw [witnessSixEq_def, fourierCoeff_add, fourierCoeff_smul]
  have hf1 : fourierCoeff 6 (regularKgon 6 1) (3 : Fin 6) = 0 := by
    simpa using fourierCoeff_regularKgon (by decide : 1 ≤ 6) (1 : Fin 6) (3 : Fin 6)
  have hf2 : fourierCoeff 6 (regularKgon 6 2) (3 : Fin 6) = 0 := by
    simpa using fourierCoeff_regularKgon (by decide : 1 ≤ 6) (2 : Fin 6) (3 : Fin 6)
  rw [hf1, hf2]; simp

/-- `witnessSixEq` saturates equality in `discrete_wirtinger_S` for `k = 6, m = 2`. -/
theorem discrete_wirtinger_S_witnessSixEq_eq_zero : coeffS 6 2 0 *
        (finL2Sq (cycDiff witnessSixEq) - 4 * Real.sin (Real.pi / 6) ^ 2 * finL2Sq witnessSixEq) +
      ∑ l ∈ Finset.range (2 - 1), coeffS 6 2 (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) witnessSixEq) +
          (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • iterCycDiff l witnessSixEq) = 0 :=
  (sum_coeffS_eq_sum_coeffQ (k := 6) (m := 2) (by decide) witnessSixEq).trans
    discrete_wirtinger_Q_witnessSixEq_eq_zero

end RigidityAndWitnesses

end Papers.arxiv_2111_13352.DiscreteFourier
