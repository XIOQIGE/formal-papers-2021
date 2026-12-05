module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.Defs

/-!
# Explicit Eisenstein Coefficients `αₙ` and `βₙ`

This module defines the rational Eisenstein coefficients `alpha a b n` (`αₙ`) and `beta a b n`
(`βₙ`) of `Ψ₈(z)^a Ψ₈(3z)^b` and `φ(z)^a φ(3z)^b` from Section 4 (Propositions `thchi1`–`thchi12`)
of Akbary and Aygin (`arXiv:2107.00787`), together with case-by-case unfolding formulas.

## Main declarations

* `Papers.arxiv_2107_00787.alpha`, `Papers.arxiv_2107_00787.beta`: rational Eisenstein
  coefficients for `a + b ≥ 4` even (zero outside that domain).
* `Papers.arxiv_2107_00787.alpha_zero`, `Papers.arxiv_2107_00787.beta_zero`,
  `Papers.arxiv_2107_00787.alpha_eq_zero_of_lt`, `Papers.arxiv_2107_00787.beta_eq_zero_of_lt`:
  boundary and domain-guard evaluations.
* `Papers.arxiv_2107_00787.alpha_of_even_four_dvd`, `alpha_of_odd_not_four_dvd`,
  `alpha_of_even_not_four_dvd`, `alpha_of_odd_four_dvd`, and `beta_of_*`: explicit unfolding
  lemmas across the four parity/mod-4 cases of Propositions 4.1–4.4.
-/

public section

namespace Papers.arxiv_2107_00787

private noncomputable def sigmaDivRat {u v : ℕ} (m d : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (n : ℕ) : ℚ :=
  if d ∣ n then sigmaTwistedRat m ε ψ (n / d) else 0

private lemma sigmaDivRat_zero {u v : ℕ} (m d : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) :
    sigmaDivRat m d ε ψ 0 = 0 := by
  simp [sigmaDivRat]

private noncomputable def alphaCase1 (a b n : ℕ) : ℚ :=
  if n = 0 then 0 else
  let k := (a + b) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
  let t : ℚ := (-3 : ℚ) ^ (a / 2);
  let den := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1);
  let a4 := (s - 1) / (2 ^ (4 * k) * den);
  let a8 := (2 ^ (2 * k) + 1 - s) / (2 ^ (4 * k) * den);
  let a16 := -(2 ^ (2 * k)) / (2 ^ (4 * k) * den);
  (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
    (a4 * ((t - 1) * sigmaDivRat (2 * k - 1) 4 chi1Rat chi1Rat n +
        (3 ^ (2 * k) - t) * sigmaDivRat (2 * k - 1) 12 chi1Rat chi1Rat n) +
     a8 * ((t - 1) * sigmaDivRat (2 * k - 1) 8 chi1Rat chi1Rat n +
        (3 ^ (2 * k) - t) * sigmaDivRat (2 * k - 1) 24 chi1Rat chi1Rat n) +
     a16 * ((t - 1) * sigmaDivRat (2 * k - 1) 16 chi1Rat chi1Rat n +
        (3 ^ (2 * k) - t) * sigmaDivRat (2 * k - 1) 48 chi1Rat chi1Rat n))

private noncomputable def alphaCase3 (a b n : ℕ) : ℚ :=
  if n = 0 then 0 else
  let k := (a + b - 2) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
  let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
  let den : ℚ := 2 ^ (2 * k + 1) + 1;
  let a4 := (1 - s) / (2 ^ (4 * k + 2) * den);
  let a8 := (2 ^ (2 * k + 1) - (1 - s)) / (2 ^ (4 * k + 2) * den);
  let a16 := -(1 : ℚ) / (2 ^ (2 * k + 1) * den);
  (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
    (a4 * (sigmaDivRat (2 * k) 4 chi1Rat chiNeg3Rat n -
        s * t * sigmaDivRat (2 * k) 4 chiNeg3Rat chi1Rat n) +
     a8 * (sigmaDivRat (2 * k) 8 chi1Rat chiNeg3Rat n -
        t * sigmaDivRat (2 * k) 8 chiNeg3Rat chi1Rat n) +
     a16 * (sigmaDivRat (2 * k) 16 chi1Rat chiNeg3Rat n +
        t * sigmaDivRat (2 * k) 16 chiNeg3Rat chi1Rat n))

private noncomputable def alphaCase4 (a b n : ℕ) : ℚ :=
  if n = 0 then 0 else
  let k := (a + b - 2) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
  let t : ℚ := (-3 : ℚ) ^ (a / 2);
  let den : ℚ := 3 ^ (2 * k + 1) + 1;
  let a2 := -(t - 1) / (2 ^ (4 * k + 2) * den);
  let a4 := (t - 1) / (2 ^ (4 * k + 2) * den);
  let a6 := (3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den);
  let a12 := -(3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den);
  (-(4 * k + 2 : ℚ)) / chiNeg4Rat.generalizedBernoulli (2 * k + 1) *
    (a2 * (sigmaDivRat (2 * k) 2 chi1Rat chiNeg4Rat n +
        s * sigmaDivRat (2 * k) 2 chiNeg4Rat chi1Rat n) +
     a4 * (sigmaDivRat (2 * k) 4 chi1Rat chiNeg4Rat n +
        s * 2 ^ (2 * k) * sigmaDivRat (2 * k) 4 chiNeg4Rat chi1Rat n) +
     a6 * (sigmaDivRat (2 * k) 6 chi1Rat chiNeg4Rat n -
        s * sigmaDivRat (2 * k) 6 chiNeg4Rat chi1Rat n) +
     a12 * (sigmaDivRat (2 * k) 12 chi1Rat chiNeg4Rat n -
        s * 2 ^ (2 * k) * sigmaDivRat (2 * k) 12 chiNeg4Rat chi1Rat n))

private noncomputable def alphaCase12 (a b n : ℕ) : ℚ :=
  if n = 0 then 0 else
  let k := (a + b) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
  let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
  let a42 : ℚ := 1 / 2 ^ (4 * k);
  let a44 : ℚ := -1 / 2 ^ (4 * k);
  let a52 : ℚ := s / 2 ^ (4 * k);
  let a54 : ℚ := s / 2 ^ (2 * k + 1);
  (-(4 * k : ℚ)) / chi12Rat.generalizedBernoulli (2 * k) *
    (a42 * (sigmaDivRat (2 * k - 1) 2 chi1Rat chi12Rat n -
        t * sigmaDivRat (2 * k - 1) 2 chiNeg3Rat chiNeg4Rat n) +
     a44 * (sigmaDivRat (2 * k - 1) 4 chi1Rat chi12Rat n +
        t * sigmaDivRat (2 * k - 1) 4 chiNeg3Rat chiNeg4Rat n) +
     a52 * (sigmaDivRat (2 * k - 1) 2 chiNeg4Rat chiNeg3Rat n -
        t * sigmaDivRat (2 * k - 1) 2 chi12Rat chi1Rat n) +
     a54 * (sigmaDivRat (2 * k - 1) 4 chiNeg4Rat chiNeg3Rat n +
        t * sigmaDivRat (2 * k - 1) 4 chi12Rat chi1Rat n))

private noncomputable def betaCase1 (a b n : ℕ) : ℚ :=
  if n = 0 then 1 else
  let k := (a + b) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
  let t : ℚ := (-3 : ℚ) ^ (a / 2);
  let den := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1);
  let b1 := s / den;
  let b2 := -(1 + s) / den;
  let b4 := 2 ^ (2 * k) / den;
  (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
    (b1 * ((t - 1) * sigmaDivRat (2 * k - 1) 1 chi1Rat chi1Rat n +
        (3 ^ (2 * k) - t) * sigmaDivRat (2 * k - 1) 3 chi1Rat chi1Rat n) +
     b2 * ((t - 1) * sigmaDivRat (2 * k - 1) 2 chi1Rat chi1Rat n +
        (3 ^ (2 * k) - t) * sigmaDivRat (2 * k - 1) 6 chi1Rat chi1Rat n) +
     b4 * ((t - 1) * sigmaDivRat (2 * k - 1) 4 chi1Rat chi1Rat n +
        (3 ^ (2 * k) - t) * sigmaDivRat (2 * k - 1) 12 chi1Rat chi1Rat n))

private noncomputable def betaCase3 (a b n : ℕ) : ℚ :=
  if n = 0 then 1 else
  let k := (a + b - 2) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
  let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
  let den : ℚ := 2 ^ (2 * k + 1) + 1;
  let b1 := -s / den;
  let b2 := (1 + s) / den;
  let b4 := 2 ^ (2 * k + 1) / den;
  (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
    (b1 * (sigmaDivRat (2 * k) 1 chi1Rat chiNeg3Rat n +
        t * sigmaDivRat (2 * k) 1 chiNeg3Rat chi1Rat n) +
     b2 * (sigmaDivRat (2 * k) 2 chi1Rat chiNeg3Rat n -
        s * t * sigmaDivRat (2 * k) 2 chiNeg3Rat chi1Rat n) +
     b4 * (sigmaDivRat (2 * k) 4 chi1Rat chiNeg3Rat n +
        t * sigmaDivRat (2 * k) 4 chiNeg3Rat chi1Rat n))

private noncomputable def betaCase4 (a b n : ℕ) : ℚ :=
  if n = 0 then 1 else
  let k := (a + b - 2) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
  let t : ℚ := (-3 : ℚ) ^ (a / 2);
  let den : ℚ := 3 ^ (2 * k + 1) + 1;
  let b1 := -(t - 1) / den;
  let b3 := (3 ^ (2 * k + 1) + t) / den;
  (-(4 * k + 2 : ℚ)) / chiNeg4Rat.generalizedBernoulli (2 * k + 1) *
    (b1 * (sigmaDivRat (2 * k) 1 chi1Rat chiNeg4Rat n +
        s * 2 ^ (2 * k) * sigmaDivRat (2 * k) 1 chiNeg4Rat chi1Rat n) +
     b3 * (sigmaDivRat (2 * k) 3 chi1Rat chiNeg4Rat n -
        s * 2 ^ (2 * k) * sigmaDivRat (2 * k) 3 chiNeg4Rat chi1Rat n))

private noncomputable def betaCase12 (a b n : ℕ) : ℚ :=
  if n = 0 then 1 else
  let k := (a + b) / 4;
  let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
  let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
  let b41 : ℚ := 1;
  let b51 : ℚ := -s * 2 ^ (2 * k - 1);
  (-(4 * k : ℚ)) / chi12Rat.generalizedBernoulli (2 * k) *
    (b41 * (sigmaDivRat (2 * k - 1) 1 chi1Rat chi12Rat n +
        t * sigmaDivRat (2 * k - 1) 1 chiNeg3Rat chiNeg4Rat n) +
     b51 * (sigmaDivRat (2 * k - 1) 1 chiNeg4Rat chiNeg3Rat n +
        t * sigmaDivRat (2 * k - 1) 1 chi12Rat chi1Rat n))

/-- The Eisenstein coefficient `αₙ` of `Ψ₈(z)^a Ψ₈(3z)^b` for `a + b ≥ 4` even. Returns `0`
outside the domain `4 ≤ a + b ∧ Even (a + b)`. -/
noncomputable def alpha (a b n : ℕ) : ℚ :=
  if 4 ≤ a + b ∧ Even (a + b) then
    if Even a then
      if 4 ∣ a + b then alphaCase1 a b n else alphaCase4 a b n
    else
      if 4 ∣ a + b then alphaCase12 a b n else alphaCase3 a b n
  else 0

/-- The Eisenstein coefficient `βₙ` of `φ(z)^a φ(3z)^b` for `a + b ≥ 4` even. Returns `0`
outside the domain `4 ≤ a + b ∧ Even (a + b)`. -/
noncomputable def beta (a b n : ℕ) : ℚ :=
  if 4 ≤ a + b ∧ Even (a + b) then
    if Even a then
      if 4 ∣ a + b then betaCase1 a b n else betaCase4 a b n
    else
      if 4 ∣ a + b then betaCase12 a b n else betaCase3 a b n
  else 0

@[simp]
theorem alpha_zero (a b : ℕ) : alpha a b 0 = 0 := by
  simp only [alpha, alphaCase1, alphaCase3, alphaCase4, alphaCase12, ↓reduceIte]
  split_ifs <;> rfl

@[simp]
theorem beta_zero {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    beta a b 0 = 1 := by
  simp only [beta, hab4, hab, and_self, ↓reduceIte, betaCase1, betaCase3, betaCase4, betaCase12]
  split_ifs <;> rfl

theorem alpha_eq_zero_of_lt {a b : ℕ} (h : a + b < 4) (n : ℕ) : alpha a b n = 0 := by
  rw [alpha, ite_eq_right_iff.mpr fun h' ↦ absurd h'.1 (by omega)]

theorem beta_eq_zero_of_lt {a b : ℕ} (h : a + b < 4) (n : ℕ) : beta a b n = 0 := by
  rw [beta, ite_eq_right_iff.mpr fun h' ↦ absurd h'.1 (by omega)]

/-- Evaluation of `αₙ` when `a, b` are even and `4 ∣ a + b` (`a + b = 4k ≥ 4`). -/
theorem alpha_of_even_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b)
    (hn : n ≠ 0) :
    alpha a b n =
      let k := (a + b) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
      let t : ℚ := (-3 : ℚ) ^ (a / 2);
      let den := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1);
      let a4 := (s - 1) / (2 ^ (4 * k) * den);
      let a8 := (2 ^ (2 * k) + 1 - s) / (2 ^ (4 * k) * den);
      let a16 := -(2 ^ (2 * k)) / (2 ^ (4 * k) * den);
      (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
        (a4 * ((t - 1) *
              (if 4 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 4) else 0) +
            (3 ^ (2 * k) - t) *
              (if 12 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 12) else 0)) +
         a8 * ((t - 1) *
              (if 8 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 8) else 0) +
            (3 ^ (2 * k) - t) *
              (if 24 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 24) else 0)) +
         a16 * ((t - 1) *
              (if 16 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 16) else 0) +
            (3 ^ (2 * k) - t) *
              (if 48 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 48) else 0))) := by
  have hab : Even (a + b) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  rw [alpha, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_left_iff.mpr fun h' ↦ absurd ha h', ite_eq_left_iff.mpr fun h' ↦ absurd h4 h',
    alphaCase1, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat]

/-- Evaluation of `αₙ` when `a, b` are odd and `¬ 4 ∣ a + b` (`a + b = 4k + 2 ≥ 6`). -/
theorem alpha_of_odd_not_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ha : Odd a) (h4 : ¬ 4 ∣ a + b) (hn : n ≠ 0) :
    alpha a b n =
      let k := (a + b - 2) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
      let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
      let den : ℚ := 2 ^ (2 * k + 1) + 1;
      let a4 := (1 - s) / (2 ^ (4 * k + 2) * den);
      let a8 := (2 ^ (2 * k + 1) - (1 - s)) / (2 ^ (4 * k + 2) * den);
      let a16 := -(1 : ℚ) / (2 ^ (2 * k + 1) * den);
      (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
        (a4 * ((if 4 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (n / 4) else 0) -
            s * t * (if 4 ∣ n then sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (n / 4) else 0)) +
         a8 * ((if 8 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (n / 8) else 0) -
            t * (if 8 ∣ n then sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (n / 8) else 0)) +
         a16 * ((if 16 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (n / 16) else 0) +
            t * (if 16 ∣ n then sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (n / 16) else 0))) := by
  have hna : ¬ Even a := Nat.not_even_iff_odd.mpr ha
  rw [alpha, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_right_iff.mpr fun h' ↦ absurd h' hna, ite_eq_right_iff.mpr fun h' ↦ absurd h' h4,
    alphaCase3, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat]

/-- Evaluation of `αₙ` when `a, b` are even and `¬ 4 ∣ a + b` (`a + b = 4k + 2 ≥ 6`). -/
theorem alpha_of_even_not_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ha : Even a) (h4 : ¬ 4 ∣ a + b) (hn : n ≠ 0) :
    alpha a b n =
      let k := (a + b - 2) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
      let t : ℚ := (-3 : ℚ) ^ (a / 2);
      let den : ℚ := 3 ^ (2 * k + 1) + 1;
      let a2 := -(t - 1) / (2 ^ (4 * k + 2) * den);
      let a4 := (t - 1) / (2 ^ (4 * k + 2) * den);
      let a6 := (3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den);
      let a12 := -(3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * den);
      (-(4 * k + 2 : ℚ)) / chiNeg4Rat.generalizedBernoulli (2 * k + 1) *
        (a2 * ((if 2 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n / 2) else 0) +
            s * (if 2 ∣ n then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n / 2) else 0)) +
         a4 * ((if 4 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n / 4) else 0) +
            s * 2 ^ (2 * k) *
              (if 4 ∣ n then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n / 4) else 0)) +
         a6 * ((if 6 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n / 6) else 0) -
            s * (if 6 ∣ n then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n / 6) else 0)) +
         a12 * ((if 12 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n / 12) else 0) -
            s * 2 ^ (2 * k) *
              (if 12 ∣ n then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n / 12) else 0))) := by
  rw [alpha, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_left_iff.mpr fun h' ↦ absurd ha h', ite_eq_right_iff.mpr fun h' ↦ absurd h' h4,
    alphaCase4, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat]

/-- Evaluation of `αₙ` when `a, b` are odd and `4 ∣ a + b` (`a + b = 4k ≥ 4`). -/
theorem alpha_of_odd_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (ha : Odd a) (h4 : 4 ∣ a + b)
    (hn : n ≠ 0) :
    alpha a b n =
      let k := (a + b) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
      let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
      let a42 : ℚ := 1 / 2 ^ (4 * k);
      let a44 : ℚ := -1 / 2 ^ (4 * k);
      let a52 : ℚ := s / 2 ^ (4 * k);
      let a54 : ℚ := s / 2 ^ (2 * k + 1);
      (-(4 * k : ℚ)) / chi12Rat.generalizedBernoulli (2 * k) *
        (a42 * ((if 2 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat (n / 2) else 0) -
            t * (if 2 ∣ n then sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat (n / 2) else 0)) +
         a44 * ((if 4 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat (n / 4) else 0) +
            t * (if 4 ∣ n then sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat (n / 4) else 0)) +
         a52 * ((if 2 ∣ n then sigmaTwistedRat (2 * k - 1) chiNeg4Rat chiNeg3Rat (n / 2) else 0) -
            t * (if 2 ∣ n then sigmaTwistedRat (2 * k - 1) chi12Rat chi1Rat (n / 2) else 0)) +
         a54 * ((if 4 ∣ n then sigmaTwistedRat (2 * k - 1) chiNeg4Rat chiNeg3Rat (n / 4) else 0) +
            t * (if 4 ∣ n then sigmaTwistedRat (2 * k - 1) chi12Rat chi1Rat (n / 4) else 0))) := by
  have hab : Even (a + b) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hna : ¬ Even a := Nat.not_even_iff_odd.mpr ha
  rw [alpha, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_right_iff.mpr fun h' ↦ absurd h' hna, ite_eq_left_iff.mpr fun h' ↦ absurd h4 h',
    alphaCase12, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat]

/-- Evaluation of `βₙ` when `a, b` are even and `4 ∣ a + b` (`a + b = 4k ≥ 4`). -/
theorem beta_of_even_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b)
    (hn : n ≠ 0) :
    beta a b n =
      let k := (a + b) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
      let t : ℚ := (-3 : ℚ) ^ (a / 2);
      let den := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1);
      let b1 := s / den;
      let b2 := -(1 + s) / den;
      let b4 := 2 ^ (2 * k) / den;
      (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
        (b1 * ((t - 1) * sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n +
            (3 ^ (2 * k) - t) *
              (if 3 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 3) else 0)) +
         b2 * ((t - 1) *
              (if 2 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 2) else 0) +
            (3 ^ (2 * k) - t) *
              (if 6 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 6) else 0)) +
         b4 * ((t - 1) *
              (if 4 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 4) else 0) +
            (3 ^ (2 * k) - t) *
              (if 12 ∣ n then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n / 12) else 0))) := by
  have hab : Even (a + b) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  rw [beta, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_left_iff.mpr fun h' ↦ absurd ha h', ite_eq_left_iff.mpr fun h' ↦ absurd h4 h',
    betaCase1, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat, one_dvd, ↓reduceIte, Nat.div_one]

/-- Evaluation of `βₙ` when `a, b` are odd and `¬ 4 ∣ a + b` (`a + b = 4k + 2 ≥ 6`). -/
theorem beta_of_odd_not_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ha : Odd a) (h4 : ¬ 4 ∣ a + b) (hn : n ≠ 0) :
    beta a b n =
      let k := (a + b - 2) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4);
      let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
      let den : ℚ := 2 ^ (2 * k + 1) + 1;
      let b1 := -s / den;
      let b2 := (1 + s) / den;
      let b4 := 2 ^ (2 * k + 1) / den;
      (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
        (b1 * (sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n +
            t * sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n) +
         b2 * ((if 2 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (n / 2) else 0) -
            s * t * (if 2 ∣ n then sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (n / 2) else 0)) +
         b4 * ((if 4 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (n / 4) else 0) +
            t * (if 4 ∣ n then sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (n / 4) else 0))) := by
  have hna : ¬ Even a := Nat.not_even_iff_odd.mpr ha
  rw [beta, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_right_iff.mpr fun h' ↦ absurd h' hna, ite_eq_right_iff.mpr fun h' ↦ absurd h' h4,
    betaCase3, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat, one_dvd, ↓reduceIte, Nat.div_one]

/-- Evaluation of `βₙ` when `a, b` are even and `¬ 4 ∣ a + b` (`a + b = 4k + 2 ≥ 6`). -/
theorem beta_of_even_not_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ha : Even a) (h4 : ¬ 4 ∣ a + b) (hn : n ≠ 0) :
    beta a b n =
      let k := (a + b - 2) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
      let t : ℚ := (-3 : ℚ) ^ (a / 2);
      let den : ℚ := 3 ^ (2 * k + 1) + 1;
      let b1 := -(t - 1) / den;
      let b3 := (3 ^ (2 * k + 1) + t) / den;
      (-(4 * k + 2 : ℚ)) / chiNeg4Rat.generalizedBernoulli (2 * k + 1) *
        (b1 * (sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n +
            s * 2 ^ (2 * k) * sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat n) +
         b3 * ((if 3 ∣ n then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n / 3) else 0) -
            s * 2 ^ (2 * k) *
              (if 3 ∣ n then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n / 3) else 0))) := by
  rw [beta, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_left_iff.mpr fun h' ↦ absurd ha h', ite_eq_right_iff.mpr fun h' ↦ absurd h' h4,
    betaCase4, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat, one_dvd, ↓reduceIte, Nat.div_one]

/-- Evaluation of `βₙ` when `a, b` are odd and `4 ∣ a + b` (`a + b = 4k ≥ 4`). -/
theorem beta_of_odd_four_dvd {a b n : ℕ} (hab4 : 4 ≤ a + b) (ha : Odd a) (h4 : 4 ∣ a + b)
    (hn : n ≠ 0) :
    beta a b n =
      let k := (a + b) / 4;
      let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4);
      let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2);
      let b41 : ℚ := 1;
      let b51 : ℚ := -s * 2 ^ (2 * k - 1);
      (-(4 * k : ℚ)) / chi12Rat.generalizedBernoulli (2 * k) *
        (b41 * (sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n +
            t * sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n) +
         b51 * (sigmaTwistedRat (2 * k - 1) chiNeg4Rat chiNeg3Rat n +
            t * sigmaTwistedRat (2 * k - 1) chi12Rat chi1Rat n)) := by
  have hab : Even (a + b) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hna : ¬ Even a := Nat.not_even_iff_odd.mpr ha
  rw [beta, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hab4, hab⟩ h',
    ite_eq_right_iff.mpr fun h' ↦ absurd h' hna, ite_eq_left_iff.mpr fun h' ↦ absurd h4 h',
    betaCase12, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
  simp only [sigmaDivRat, one_dvd, ↓reduceIte, Nat.div_one]

end Papers.arxiv_2107_00787
