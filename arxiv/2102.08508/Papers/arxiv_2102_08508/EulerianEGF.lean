module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.GeneratingSeries

/-!
# Exponential Generating Function of the Eulerian Polynomials

This module proves Equations (1.1) (`\label{gf:A}`) and (1.2) (`\label{Eulequ}`) of Tongyuan Zhao,
Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`)
under standard Lean axioms:
$$
\sum_{n \ge 0} A_n(t) \frac{x^n}{n!} = \frac{t - 1}{t - e^{(t - 1) x}}, \qquad
A(t, x) = \frac{t - 1}{t - e^{(t - 1) x}} - 1 = \frac{e^{(1 - t) x} - 1}{1 - t e^{(1 - t) x}}.
$$

## Main declarations

* `Papers.«arxiv-2102.08508».expTSubOneX`, `Papers.«arxiv-2102.08508».expOneSubTX`: formal
  exponentials $e^{(t - 1) x}$ and $e^{(1 - t) x}$ in `MvPowerSeries (Fin 2) R`.
* `Papers.«arxiv-2102.08508».descentGenPoly_succ`, `Papers.«arxiv-2102.08508».eulerianSeq_succ`:
  recurrence $A_{n+1}(t) = (1 + n t) A_n(t) + t(1 - t) A_n'(t)$ for all $n \ge 0$ and its
  coefficient form $A(n + 1, d) = (d + 1) A(n, d) + (n + 1 - d) A(n, d - 1)$.
* `Papers.«arxiv-2102.08508».t_sub_exp_mul_eulerianFullGF`,
  `Papers.«arxiv-2102.08508».eulerianFullGF_eq_invOfUnit`,
  `Papers.«arxiv-2102.08508».eulerianFullGF_eq_div`: Equation (1.1) (`\label{gf:A}`) in ring,
  `invOfUnit`, and field-inverse forms.
* `Papers.«arxiv-2102.08508».t_sub_exp_mul_eulerianGF`,
  `Papers.«arxiv-2102.08508».one_sub_t_exp_mul_eulerianGF`,
  `Papers.«arxiv-2102.08508».eulerianGF_eq_sub_one`,
  `Papers.«arxiv-2102.08508».eulerianGF_eq_expOneSubTX_div`: Equation (1.2) (`\label{Eulequ}`) in
  ring and field-inverse forms.
* `Papers.«arxiv-2102.08508».t_sub_exp_mul_one_add_eulerianGF`: auxiliary cleared-denominator
  relation $(t - e^{(t-1)x}) (1 + (1 + t) A(t, x)) = t e^{(t-1)x} - 1$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, lines 187–200):
  Equations (1.1) (`\label{gf:A}`) and (1.2) (`\label{Eulequ}`).
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries
open scoped Polynomial

/-! ### 1. Recurrence for `descentGenPoly` and `eulerianSeq` across all $n \ge 0$ -/

/-- Recurrence $A_{n+1}(X) = (1 + n X) A_n(X) + X (1 - X) A_n'(X)$ for all $n \ge 0$
(including $n = 0$, where $A_0(X) = 1$). -/
theorem descentGenPoly_succ (R : Type*) [CommRing R] (n : ℕ) :
    descentGenPoly R (n + 1) =
      (1 + Polynomial.C (n : R) * Polynomial.X) * descentGenPoly R n +
        Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (descentGenPoly R n) := by
  rcases n with _ | m
  · simp
  · rw [descentGenPoly_eq_hirzebruchEulerianPoly R (Nat.succ_pos (m + 1)),
      descentGenPoly_eq_hirzebruchEulerianPoly R (Nat.succ_pos m)]
    exact Polynomial.hirzebruchEulerianPoly_succ R (Nat.succ_pos m)

/-- Coefficient recurrence $A(n + 1, d) = (d + 1) A(n, d) + (n + 1 - d) A(n, d - 1)$ over
$\mathbb{Z}$ for all $n, d \in \mathbb{N}$. -/
theorem eulerianSeq_succ (n d : ℕ) :
    (eulerianSeq (n + 1 : ℕ) (d : ℤ) : ℤ) =
      ((d : ℤ) + 1) * (eulerianSeq n d : ℤ) +
        ((n : ℤ) + 1 - (d : ℤ)) * (eulerianSeq n ((d : ℤ) - 1) : ℤ) := by
  rcases d with _ | k
  · rw [Nat.cast_zero, zero_add, one_mul,
      eulerianSeq_eq_zero_of_lt_zero_right _ (by omega : (0 : ℤ) - 1 < 0), Nat.cast_zero,
      mul_zero, add_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, eulerianSeq_natCast,
      eulerianSeq_natCast, Nat.eulerianNumber_succ_zero, Nat.eulerianNumber_zero_right]
  · rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, eulerianSeq_natCast,
      eulerianSeq_natCast, eulerianSeq_natCast, Nat.eulerianNumber_succ_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn]
      push_cast
      ring
    · have hzero : n.eulerianNumber k = 0 := by
        rcases n with _ | m
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          exact Nat.eulerianNumber_zero_succ r
        · exact Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m) (by omega)
      simp only [hzero, mul_zero, add_zero, Nat.cast_zero]
      push_cast
      ring

/-! ### 2. Formal exponentials $e^{(t - 1) x}$ and $e^{(1 - t) x}$ -/

section Exponentials

private lemma constantCoeff_t_sub_one_mul_x (R : Type*) [CommRing R] :
    constantCoeff (((X 0 - 1) * X 1 : MvPowerSeries (Fin 2) R)) = 0 := by simp

private lemma constantCoeff_one_sub_t_mul_x (R : Type*) [CommRing R] :
    constantCoeff (((1 - X 0) * X 1 : MvPowerSeries (Fin 2) R)) = 0 := by simp

private lemma pderiv_zero_X_zero (R : Type*) [CommRing R] :
    MvPowerSeries.pderiv (0 : Fin 2) (X 0 : MvPowerSeries (Fin 2) R) = 1 := by simp

private lemma pderiv_zero_X_one (R : Type*) [CommRing R] :
    MvPowerSeries.pderiv (0 : Fin 2) (X 1 : MvPowerSeries (Fin 2) R) = 0 := by
  rw [pderiv_X, Pi.single_eq_of_ne (by decide)]

private lemma pderiv_one_X_zero (R : Type*) [CommRing R] :
    MvPowerSeries.pderiv (1 : Fin 2) (X 0 : MvPowerSeries (Fin 2) R) = 0 := by
  rw [pderiv_X, Pi.single_eq_of_ne (by decide)]

private lemma pderiv_one_X_one (R : Type*) [CommRing R] :
    MvPowerSeries.pderiv (1 : Fin 2) (X 1 : MvPowerSeries (Fin 2) R) = 1 := by simp

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential $e^{(t - 1) x} \in \mathrm{MvPowerSeries}\ (\mathrm{Fin}\ 2)\ R$. -/
noncomputable def expTSubOneX : MvPowerSeries (Fin 2) R :=
  formalExp ((X 0 - 1) * X 1)

theorem expTSubOneX_def : expTSubOneX R = formalExp ((X 0 - 1) * X 1) := by rfl

/-- Formal exponential $e^{(1 - t) x} \in \mathrm{MvPowerSeries}\ (\mathrm{Fin}\ 2)\ R$. -/
noncomputable def expOneSubTX : MvPowerSeries (Fin 2) R :=
  formalExp ((1 - X 0) * X 1)

theorem expOneSubTX_def : expOneSubTX R = formalExp ((1 - X 0) * X 1) := by rfl

@[simp] theorem constantCoeff_expTSubOneX : constantCoeff (expTSubOneX R) = 1 :=
  constantCoeff_formalExp (constantCoeff_t_sub_one_mul_x R)

@[simp] theorem constantCoeff_expOneSubTX : constantCoeff (expOneSubTX R) = 1 :=
  constantCoeff_formalExp (constantCoeff_one_sub_t_mul_x R)

theorem expTSubOneX_mul_expOneSubTX : expTSubOneX R * expOneSubTX R = 1 := by
  rw [expTSubOneX_def, expOneSubTX_def, ← formalExp_add (constantCoeff_t_sub_one_mul_x R)
    (constantCoeff_one_sub_t_mul_x R),
    show ((X 0 - 1) * X 1 + (1 - X 0) * X 1 : MvPowerSeries (Fin 2) R) = 0 by ring,
    formalExp_zero]

theorem expOneSubTX_mul_expTSubOneX : expOneSubTX R * expTSubOneX R = 1 := by
  rw [mul_comm, expTSubOneX_mul_expOneSubTX]

theorem pderiv_zero_expTSubOneX :
    MvPowerSeries.pderiv 0 (expTSubOneX R) = X 1 * expTSubOneX R := by
  rw [expTSubOneX_def, pderiv_formalExp (constantCoeff_t_sub_one_mul_x R)]
  have hp : MvPowerSeries.pderiv (0 : Fin 2) (((X 0 - 1) * X 1 : MvPowerSeries (Fin 2) R)) = X 1 :=
    by rw [Derivation.leibniz, map_sub, pderiv_zero_X_zero, pderiv_zero_X_one,
        Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]; ring
  rw [hp, mul_comm]

theorem pderiv_one_expTSubOneX :
    MvPowerSeries.pderiv 1 (expTSubOneX R) = (X 0 - 1) * expTSubOneX R := by
  rw [expTSubOneX_def, pderiv_formalExp (constantCoeff_t_sub_one_mul_x R)]
  have hp : MvPowerSeries.pderiv (1 : Fin 2) (((X 0 - 1) * X 1 : MvPowerSeries (Fin 2) R)) =
      X 0 - 1 := by
    rw [Derivation.leibniz, map_sub, pderiv_one_X_zero, pderiv_one_X_one,
      Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [hp, mul_comm]

end Exponentials

/-! ### 3. Derivation Proof of Equations (1.1) and (1.2) -/

private noncomputable def eulerianDeriv (F : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ :=
  (1 - X 0 * X 1) * MvPowerSeries.pderiv 1 F -
    X 0 * (1 - X 0) * MvPowerSeries.pderiv 0 F

private lemma eulerianDeriv_sub (F G : MvPowerSeries (Fin 2) ℚ) :
    eulerianDeriv (F - G) = eulerianDeriv F - eulerianDeriv G := by
  simp only [eulerianDeriv, map_sub]
  ring

private lemma eulerianDeriv_mul (F G : MvPowerSeries (Fin 2) ℚ) :
    eulerianDeriv (F * G) = eulerianDeriv F * G + F * eulerianDeriv G := by
  simp only [eulerianDeriv, Derivation.leibniz, smul_eq_mul]
  ring

private lemma eulerianDeriv_t_sub_exp :
    eulerianDeriv (X 0 - expTSubOneX ℚ) = (X 0 - 1) * (X 0 - expTSubOneX ℚ) := by
  rw [eulerianDeriv, map_sub, map_sub, pderiv_one_X_zero, pderiv_zero_X_zero,
    pderiv_zero_expTSubOneX, pderiv_one_expTSubOneX]
  ring

private lemma eulerianDeriv_t_sub_one :
    eulerianDeriv (X 0 - 1) = X 0 * (X 0 - 1) := by
  rw [eulerianDeriv, map_sub, map_sub, pderiv_one_X_zero, pderiv_zero_X_zero,
    Derivation.map_one_eq_zero, Derivation.map_one_eq_zero]
  ring

private lemma coeff_X_zero_mul (d n : ℕ) (F : MvPowerSeries (Fin 2) ℚ) :
    coeff (fin2 d n) (X 0 * F) = if 1 ≤ d then coeff (fin2 (d - 1) n) F else 0 := by
  rw [mul_comm, X_def, coeff_mul_monomial]
  rcases d with _ | k
  · have hnle : ¬ Finsupp.single (0 : Fin 2) 1 ≤ fin2 0 n := fun h ↦ by
      have h0 := h 0; simp at h0
    simp [hnle]
  · have hle : Finsupp.single (0 : Fin 2) 1 ≤ fin2 (k + 1) n := fun i ↦ by fin_cases i <;> simp
    have hsub : fin2 (k + 1) n - Finsupp.single 0 1 = fin2 k n := by ext i; fin_cases i <;> simp
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hsub, mul_one]
    simp

private lemma coeff_X_one_mul (d n : ℕ) (F : MvPowerSeries (Fin 2) ℚ) :
    coeff (fin2 d n) (X 1 * F) = if 1 ≤ n then coeff (fin2 d (n - 1)) F else 0 := by
  rw [mul_comm, X_def, coeff_mul_monomial]
  rcases n with _ | m
  · have hnle : ¬ Finsupp.single (1 : Fin 2) 1 ≤ fin2 d 0 := fun h ↦ by
      have h1 := h 1; simp at h1
    simp [hnle]
  · have hle : Finsupp.single (1 : Fin 2) 1 ≤ fin2 d (m + 1) := fun i ↦ by fin_cases i <;> simp
    have hsub : fin2 d (m + 1) - Finsupp.single 1 1 = fin2 d m := by ext i; fin_cases i <;> simp
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hsub, mul_one]
    simp

private lemma coeff_pderiv_zero_fin2 (d n : ℕ) (F : MvPowerSeries (Fin 2) ℚ) :
    coeff (fin2 d n) (MvPowerSeries.pderiv 0 F) =
      coeff (fin2 (d + 1) n) F * ((d : ℚ) + 1) := by
  rw [coeff_pderiv]
  have hadd : fin2 d n + Finsupp.single 0 1 = fin2 (d + 1) n := by
    ext i; fin_cases i <;> simp
  simp [hadd]

private lemma coeff_pderiv_one_fin2 (d n : ℕ) (F : MvPowerSeries (Fin 2) ℚ) :
    coeff (fin2 d n) (MvPowerSeries.pderiv 1 F) =
      coeff (fin2 d (n + 1)) F * ((n : ℚ) + 1) := by
  rw [coeff_pderiv]
  have hadd : fin2 d n + Finsupp.single 1 1 = fin2 d (n + 1) := by
    ext i; fin_cases i <;> simp
  simp [hadd]

private lemma coeff_x_zero_expTSubOneX_rat (d : ℕ) :
    coeff (fin2 d 0) (expTSubOneX ℚ) = if d = 0 then 1 else 0 := by
  rcases d with _ | k
  · simp [fin2_zero, coeff_zero_eq_constantCoeff_apply]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hp := congr_arg (coeff (fin2 k 0)) (pderiv_zero_expTSubOneX ℚ)
    rw [coeff_pderiv_zero_fin2, coeff_X_one_mul] at hp
    simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte] at hp
    exact (mul_eq_zero.mp hp).resolve_right (by positivity)

private lemma coeff_eulerianFullGF_rat (d n : ℕ) :
    coeff (fin2 d n) (eulerianFullGF ℚ) = (eulerianSeq n d : ℚ) / n.factorial := by
  rw [coeff_eulerianFullGF]
  rfl

private lemma eulerianDeriv_eulerianFullGF :
    eulerianDeriv (eulerianFullGF ℚ) = eulerianFullGF ℚ := by
  ext m
  rw [eq_fin2 m, eulerianDeriv]
  set d := m 0
  set n := m 1
  have hexp : (1 - X 0 * X 1) * MvPowerSeries.pderiv 1 (eulerianFullGF ℚ) -
      X 0 * (1 - X 0) * MvPowerSeries.pderiv 0 (eulerianFullGF ℚ) =
      MvPowerSeries.pderiv 1 (eulerianFullGF ℚ) -
        X 0 * (X 1 * MvPowerSeries.pderiv 1 (eulerianFullGF ℚ)) -
        X 0 * MvPowerSeries.pderiv 0 (eulerianFullGF ℚ) +
        X 0 * (X 0 * MvPowerSeries.pderiv 0 (eulerianFullGF ℚ)) := by ring
  rw [hexp, map_add, map_sub, map_sub, coeff_pderiv_one_fin2, coeff_X_zero_mul,
    coeff_X_zero_mul, coeff_X_zero_mul, coeff_eulerianFullGF_rat, coeff_eulerianFullGF_rat]
  have hrec := congr_arg (Int.cast (R := ℚ)) (eulerianSeq_succ n d)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hrec
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_succ : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rcases d with _ | k
  · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, sub_zero, add_zero]
    simp only [Nat.cast_zero, eulerianSeq_eq_zero_of_lt_zero_right _ (by omega : (0 : ℤ) - 1 < 0),
      mul_zero, add_zero, zero_add, one_mul] at hrec
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl] at hrec
    rw [hrec, hfac_succ]
    field_simp
  · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    rw [ite_eq_left_iff.mpr fun h ↦ (h hk1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hk1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hk1).elim]
    simp only [Nat.add_sub_cancel, coeff_X_one_mul, coeff_pderiv_zero_fin2,
      coeff_X_zero_mul, coeff_eulerianFullGF_rat]
    have hd1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hd1] at hrec
    rcases n with _ | r
    · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
        div_one]
      have hf1 : ((0 + 1).factorial : ℚ) = 1 := by decide
      rw [hf1, div_one]
      rcases k with _ | s
      · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]
        push_cast at hrec ⊢
        linarith
      · have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
        rw [ite_eq_left_iff.mpr fun h ↦ (h hs1).elim, Nat.add_sub_cancel]
        push_cast at hrec ⊢
        linarith
    · have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
      have hrfac_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hrfac : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [ite_eq_left_iff.mpr fun h ↦ (h hr1).elim, Nat.add_sub_cancel,
        coeff_pderiv_one_fin2, coeff_eulerianFullGF_rat]
      rcases k with _ | s
      · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]
        rw [hrec, hfac_succ, hrfac]
        push_cast
        field_simp
        ring
      · have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
        rw [ite_eq_left_iff.mpr fun h ↦ (h hs1).elim, Nat.add_sub_cancel]
        rw [hrec, hfac_succ, hrfac]
        push_cast
        field_simp
        ring

private lemma t_sub_exp_mul_eulerianFullGF_rat :
    (X 0 - expTSubOneX ℚ) * eulerianFullGF ℚ = X 0 - 1 := by
  set P : MvPowerSeries (Fin 2) ℚ := (X 0 - expTSubOneX ℚ) * eulerianFullGF ℚ - (X 0 - 1)
  have hderiv : eulerianDeriv P = X 0 * P := by
    change eulerianDeriv ((X 0 - expTSubOneX ℚ) * eulerianFullGF ℚ - (X 0 - 1)) = _
    rw [eulerianDeriv_sub, eulerianDeriv_mul, eulerianDeriv_t_sub_exp,
      eulerianDeriv_eulerianFullGF, eulerianDeriv_t_sub_one]
    simp only [P]
    ring
  have hpde : MvPowerSeries.pderiv 1 P =
      X 0 * (X 1 * MvPowerSeries.pderiv 1 P) +
        X 0 * MvPowerSeries.pderiv 0 P -
        X 0 * (X 0 * MvPowerSeries.pderiv 0 P) + X 0 * P := by
    have h := hderiv
    rw [eulerianDeriv] at h
    linear_combination h
  have hbase : ∀ d : ℕ, coeff (fin2 d 0) P = 0 := fun d ↦ by
    simp only [P, map_sub, coeff_mul, coeff_X, coeff_one, fin2_eq_zero_iff, and_true]
    have hbij : ∑ x ∈ Finset.antidiagonal (fin2 d 0),
        ((if x.1 = Finsupp.single 0 1 then (1 : ℚ) else 0) - coeff x.1 (expTSubOneX ℚ)) *
          coeff x.2 (eulerianFullGF ℚ) =
        ∑ ab ∈ Finset.antidiagonal d,
          ((if fin2 ab.1 0 = Finsupp.single 0 1 then (1 : ℚ) else 0) -
            if ab.1 = 0 then 1 else 0) * (eulerianSeq 0 ab.2 : ℚ) := by
      refine Finset.sum_bij (fun p _ ↦ (p.1 0, p.2 0)) ?_ ?_ ?_ ?_
      · intro p hp
        have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
        simpa using h0
      · intro p hp q hq hpq
        have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
        have hq1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hq) 1
        simp only [Finsupp.add_apply, fin2_apply_one, Nat.add_eq_zero_iff] at hp1 hq1
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext (by ext i; fin_cases i <;> simp [hpq.1, hp1.1, hq1.1])
          (by ext i; fin_cases i <;> simp [hpq.2, hp1.2, hq1.2])
      · intro ab hab
        refine ⟨(fin2 ab.1 0, fin2 ab.2 0), ?_, by simp⟩
        rw [Finset.mem_antidiagonal, fin2_add, Finset.mem_antidiagonal.mp hab, add_zero]
      · intro p hp
        have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
        simp only [Finsupp.add_apply, fin2_apply_one, Nat.add_eq_zero_iff] at hp1
        have hp_fst : p.1 = fin2 (p.1 0) 0 := by conv_lhs => rw [eq_fin2 p.1, hp1.1]
        have hp_snd : p.2 = fin2 (p.2 0) 0 := by conv_lhs => rw [eq_fin2 p.2, hp1.2]
        rw [hp_fst, hp_snd, coeff_x_zero_expTSubOneX_rat, coeff_eulerianFullGF_rat,
          Nat.factorial_zero, Nat.cast_one, div_one]
        simp [fin2_apply_zero]
    rw [hbij]
    have hsum : ∑ x ∈ Finset.antidiagonal d,
        ((if fin2 x.1 0 = Finsupp.single 0 1 then (1 : ℚ) else 0) -
          if x.1 = 0 then 1 else 0) * (eulerianSeq 0 x.2 : ℚ) =
        (if fin2 d 0 = Finsupp.single 0 1 then (1 : ℚ) else 0) - if d = 0 then 1 else 0 := by
      have heq_s : ∀ a : ℕ, (fin2 a 0 = Finsupp.single 0 1) ↔ a = 1 := fun a ↦ by
        rw [show (Finsupp.single (0 : Fin 2) 1) = fin2 1 0 by ext i; fin_cases i <;> simp,
          fin2_inj]
        simp
      simp_rw [heq_s]
      rcases d with _ | _ | k
      · simp
      · rw [show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
        simp [eulerianSeq_zero_of_ne_zero]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro ab hab
          rw [Finset.mem_antidiagonal] at hab
          rcases eq_or_ne ab.2 0 with hb0 | hb0
          · have ha : ab.1 ≠ 1 ∧ ab.1 ≠ 0 := by omega
            simp [ha.1, ha.2]
          · simp [eulerianSeq_zero_of_ne_zero (Int.natCast_ne_zero.mpr hb0)]
    linarith
  have hall : ∀ n d : ℕ, coeff (fin2 d n) P = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · exact hbase
      · intro d
        have hc := congr_arg (coeff (fin2 d m)) hpde
        rw [coeff_pderiv_one_fin2] at hc
        simp only [map_add, map_sub, coeff_X_zero_mul, coeff_X_one_mul,
          coeff_pderiv_one_fin2, coeff_pderiv_zero_fin2] at hc
        have ht1 : (if 1 ≤ d then if 1 ≤ m then
            coeff (fin2 (d - 1) (m - 1 + 1)) P * (((m - 1 : ℕ) : ℚ) + 1) else 0 else 0) = 0 := by
          split_ifs with hd1 hm1
          · rw [ih (m - 1 + 1) (by omega), zero_mul]
          · rfl
          · rfl
        have ht2 : (if 1 ≤ d then coeff (fin2 (d - 1 + 1) m) P * (((d - 1 : ℕ) : ℚ) + 1)
            else 0) = 0 := by
          split_ifs with hd1
          · rw [ih m (by omega), zero_mul]
          · rfl
        have ht3 : (if 1 ≤ d then if 1 ≤ d - 1 then
            coeff (fin2 (d - 1 - 1 + 1) m) P * (((d - 1 - 1 : ℕ) : ℚ) + 1) else 0 else 0) = 0 := by
          split_ifs with hd1 hd2
          · rw [ih m (by omega), zero_mul]
          · rfl
          · rfl
        have ht4 : (if 1 ≤ d then coeff (fin2 (d - 1) m) P else 0) = 0 := by
          split_ifs with hd1
          · exact ih m (by omega) _
          · rfl
        rw [ht1, ht2, ht3, ht4] at hc
        have hc' : coeff (fin2 d (m + 1)) P * ((m : ℚ) + 1) = 0 := by linarith
        exact (mul_eq_zero.mp hc').resolve_right (by positivity)
  have hP0 : P = 0 := MvPowerSeries.ext fun m ↦ by rw [eq_fin2 m, hall (m 1) (m 0), map_zero]
  exact sub_eq_zero.mp hP0

section MainIdentities

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma map_algebraMap_eulerianFullGF :
    MvPowerSeries.map (algebraMap ℚ R) (eulerianFullGF ℚ) = eulerianFullGF R := by
  ext m
  rw [eq_fin2 m, coeff_map, coeff_eulerianFullGF_rat, coeff_eulerianFullGF]

private lemma map_algebraMap_expTSubOneX :
    MvPowerSeries.map (algebraMap ℚ R) (expTSubOneX ℚ) = expTSubOneX R := by
  rw [expTSubOneX_def, expTSubOneX_def,
    map_formalExp ⟨1, by simp⟩ (algebraMap ℚ R)]
  simp

/-- Cleared-denominator Eulerian generating function identity over any $\mathbb{Q}$-algebra:
$(t - e^{(t - 1) x}) \sum_{n \ge 0} A_n(t) x^n / n! = t - 1$. -/
theorem t_sub_exp_mul_eulerianFullGF :
    (X 0 - expTSubOneX R) * eulerianFullGF R = X 0 - 1 := by
  have h := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) t_sub_exp_mul_eulerianFullGF_rat
  simpa [map_mul, map_sub, map_algebraMap_expTSubOneX, map_algebraMap_eulerianFullGF] using h

/-- Exponential generating function
$\sum_{n \ge 0} A_n(t) x^n / n! = (t - 1) (t - e^{(t - 1) x})^{-1}$ via `MvPowerSeries.invOfUnit`
over any $\mathbb{Q}$-algebra. -/
theorem eulerianFullGF_eq_invOfUnit :
    eulerianFullGF R = (X 0 - 1) * MvPowerSeries.invOfUnit (X 0 - expTSubOneX R) (-1) := by
  have hconst : constantCoeff (X 0 - expTSubOneX R) = ((-1 : Rˣ) : R) := by simp
  have hinv := MvPowerSeries.mul_invOfUnit (X 0 - expTSubOneX R) (-1) hconst
  calc eulerianFullGF R
      = eulerianFullGF R * ((X 0 - expTSubOneX R) *
          MvPowerSeries.invOfUnit (X 0 - expTSubOneX R) (-1)) := by rw [hinv, mul_one]
    _ = ((X 0 - expTSubOneX R) * eulerianFullGF R) *
          MvPowerSeries.invOfUnit (X 0 - expTSubOneX R) (-1) := by ring
    _ = (X 0 - 1) * MvPowerSeries.invOfUnit (X 0 - expTSubOneX R) (-1) := by
          rw [t_sub_exp_mul_eulerianFullGF]

/-- Cleared-denominator identity for $A(t, x)$ over any $\mathbb{Q}$-algebra:
$(t - e^{(t - 1) x}) A(t, x) = e^{(t - 1) x} - 1$. -/
theorem t_sub_exp_mul_eulerianGF :
    (X 0 - expTSubOneX R) * eulerianGF R = expTSubOneX R - 1 := by
  have h := t_sub_exp_mul_eulerianFullGF R
  rw [eulerianFullGF_eq_one_add_eulerianGF, mul_add, mul_one] at h
  linear_combination h

/-- Cleared-denominator identity for $A(t, x)$ in $(1 - t)$-exponential form over any
$\mathbb{Q}$-algebra: $(1 - t e^{(1 - t) x}) A(t, x) = e^{(1 - t) x} - 1$. -/
theorem one_sub_t_exp_mul_eulerianGF :
    (1 - X 0 * expOneSubTX R) * eulerianGF R = expOneSubTX R - 1 := by
  have h := congr_arg (expOneSubTX R * ·) (t_sub_exp_mul_eulerianGF R)
  have h1 : expOneSubTX R * ((X 0 - expTSubOneX R) * eulerianGF R) =
      -(1 - X 0 * expOneSubTX R) * eulerianGF R := by
    calc expOneSubTX R * ((X 0 - expTSubOneX R) * eulerianGF R)
        = (X 0 * expOneSubTX R - expOneSubTX R * expTSubOneX R) * eulerianGF R := by ring
      _ = -(1 - X 0 * expOneSubTX R) * eulerianGF R := by
            rw [expOneSubTX_mul_expTSubOneX]; ring
  have h2 : expOneSubTX R * (expTSubOneX R - 1) = 1 - expOneSubTX R := by
    calc expOneSubTX R * (expTSubOneX R - 1)
        = expOneSubTX R * expTSubOneX R - expOneSubTX R := by ring
      _ = 1 - expOneSubTX R := by rw [expOneSubTX_mul_expTSubOneX]
  rw [h1, h2] at h
  linear_combination -h

/-- Auxiliary identity $(t - e^{(t - 1) x}) (1 + (1 + t) A(t, x)) = t e^{(t - 1) x} - 1$. -/
theorem t_sub_exp_mul_one_add_eulerianGF :
    (X 0 - expTSubOneX R) * (1 + (1 + X 0) * eulerianGF R) = X 0 * expTSubOneX R - 1 := by
  calc (X 0 - expTSubOneX R) * (1 + (1 + X 0) * eulerianGF R)
      = (X 0 - expTSubOneX R) + (1 + X 0) * ((X 0 - expTSubOneX R) * eulerianGF R) := by ring
    _ = (X 0 - expTSubOneX R) + (1 + X 0) * (expTSubOneX R - 1) := by
          rw [t_sub_exp_mul_eulerianGF]
    _ = X 0 * expTSubOneX R - 1 := by ring

end MainIdentities

section FieldIdentities

variable (K : Type*) [Field K] [CharZero K]

theorem t_sub_expTSubOneX_ne_zero : (X 0 - expTSubOneX K) ≠ 0 := fun h ↦ by
  have hc := congr_arg constantCoeff h
  simp at hc

theorem one_sub_t_expOneSubTX_ne_zero : (1 - X 0 * expOneSubTX K) ≠ 0 := fun h ↦ by
  have hc := congr_arg constantCoeff h
  simp at hc

/-- Exponential generating function of Eulerian polynomials over any characteristic-zero field:
$\sum_{n \ge 0} A_n(t) x^n / n! = (t - 1) (t - e^{(t - 1) x})^{-1}$. -/
theorem eulerianFullGF_eq_div :
    eulerianFullGF K = (X 0 - 1) * (X 0 - expTSubOneX K)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact t_sub_exp_mul_eulerianFullGF K

/-- Rational formula for $A(t, x)$ over any characteristic-zero field:
$A(t, x) = (t - 1) (t - e^{(t - 1) x})^{-1} - 1$. -/
theorem eulerianGF_eq_sub_one :
    eulerianGF K = (X 0 - 1) * (X 0 - expTSubOneX K)⁻¹ - 1 := by
  have h := eulerianFullGF_eq_one_add_eulerianGF K
  rw [eulerianFullGF_eq_div] at h
  linear_combination -h

/-- Rational formula for $A(t, x)$ in $(1 - t)$-exponential form over any characteristic-zero
field: $A(t, x) = (e^{(1 - t) x} - 1) (1 - t e^{(1 - t) x})^{-1}$. -/
theorem eulerianGF_eq_expOneSubTX_div :
    eulerianGF K = (expOneSubTX K - 1) * (1 - X 0 * expOneSubTX K)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact one_sub_t_exp_mul_eulerianGF K

end FieldIdentities

end Papers.arxiv_2102_08508

end
