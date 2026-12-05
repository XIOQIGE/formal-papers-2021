module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equivalence, Transformations, and Representation Roots (`arXiv:2103.17036v1`)

This module formalizes Section 1.1 and the first theorem of Section 1.2 of Celis and Almeida:
quadratic residuosity of the determinant modulo properly represented numbers, uniqueness and
transformation behavior of representation roots, transitivity of containment, determinant
constraints for equivalence, opposite forms, contiguous forms, inheritance of representations,
and proper equivalence to `(M, N, (N² - D) / M)`.

## Main declarations

* `Papers.arxiv_2103_17036.quadRes_identity_of_coprime_eval` and
  `quadRes_gaussDet_of_coprime_eval`: Section 1.1 Teorema 1.1 (`main.tex:88-91`).
* `Papers.arxiv_2103_17036.reprRoot_sub_bezout` and `belongsToRoot_iff_reprRoot`:
  Section 1.1 Observation 1 (`main.tex:122-145`).
* `Papers.arxiv_2103_17036.dvd_gaussDet_of_isContainedIn` and `gaussDet_eq_of_isEquiv`:
  Section 1.1 Observation 2 (`main.tex:177-179`).
* `Papers.arxiv_2103_17036.IsContainedIn.trans`, `IsProperlyContainedIn.trans`,
  `IsProperlyEquiv.refl`, `IsProperlyEquiv.symm`, `IsProperlyEquiv.trans`:
  Section 1.1 Teorema 1.2 (`main.tex:192-194`).
* `Papers.arxiv_2103_17036.det_sq_eq_one_of_isEquiv` and
  `not_det_sq_eq_one_of_isEquiv_det_zero`: Section 1.1 Observation 3 (`main.tex:196-198`) and
  degenerate `D = 0` counterexample.
* `Papers.arxiv_2103_17036.isProperlyEquiv_swap_neg`, `isImproperlyEquiv_opposite`,
  `isEquiv_dichotomy`, `isContainedIn_dichotomy`, `isContainedIn_left_dichotomy`, and
  `not_isProperlyContainedIn_of_det_zero`: opposite forms (`main.tex:205-214`).
* `Papers.arxiv_2103_17036.IsContiguous.isProperlyEquiv` and
  `not_isEquiv_of_isContiguous_c_zero`: Section 1.1 Observation 4 (`main.tex:223-224`) and
  `c = 0` counterexample.
* `Papers.arxiv_2103_17036.exists_eval_eq_of_isContainedIn` and
  `exists_eval_eq_iff_of_isEquiv`: Section 1.1 Teorema 1.3 and Observation 5 (`main.tex:227-246`).
* `Papers.arxiv_2103_17036.belongsToRoot_of_substForm`: Section 1.1 Teorema 1.4
  (`main.tex:248-260`).
* `Papers.arxiv_2103_17036.isProperlyEquiv_reprForm`: Section 1.2 first theorem
  (`main.tex:265-267`).

## Source correspondence

* `main.tex` (`arXiv:2103.17036v1`), lines 88–267.

## Source notes

* Eq. (1) / `b'` (`main.tex:161, 167`): misprints `αβ + βγ` for `αδ + βγ`.
* Observations 2–3 (`main.tex:178, 197`) and containment dichotomies (`main.tex:213`, whereas
  equivalence dichotomy holds unconditionally): require nonzero determinant
  (`gaussDet f ≠ 0` / `gaussDet f' ≠ 0`); `(1, 0, 0)` maps to itself via `diag(1, 2)` of
  determinant `2` and is contained in `(1, 0, 1)` only via `det = 0`.
* Teorema 1.4 (`main.tex:251, 257`) misprints the coefficients of `F'` as `a, b, c` instead of
  `a', b', c'` and writes `η n` instead of `δ n`.
* Observation 4 (`main.tex:223`) requires `f₁.c ≠ 0`; `(1, 1, 0)` and `(0, -1, 2)` are contiguous
  of determinant `1` yet inequivalent.
* Theorem 1.5 (`main.tex:266`) requires `M ≠ 0` so `(N² - D) / M` is an exact quotient.
-/

public section

namespace Papers.arxiv_2103_17036

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Representation and quadratic residue of the determinant (Thm. 1.1, Obs. 1) -/

/-- Algebraic identity underlying Gauss's theorem on coprime representations:
when `μ m + ν n = 1` and `ϑ = μ (b m + c n) - ν (a m + b n)`, we have
`M (a ν² - 2 b μ ν + c μ²) = ϑ² - (b² - a c)`. -/
theorem quadRes_identity_of_coprime_eval {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {m n μ ν M : ℤ} (hM : f.eval m n = M) (hbez : μ * m + ν * n = 1) :
    M * (f.a * ν ^ 2 - 2 * gaussB f * μ * ν + f.c * μ ^ 2) =
      (μ * (gaussB f * m + f.c * n) - ν * (f.a * m + gaussB f * n)) ^ 2 - gaussDet f := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have hdet : gaussDet f = b ^ 2 - f.a * f.c := by simp [gaussDet_def, hgb]
  have hev : f.a * m ^ 2 + 2 * b * m * n + f.c * n ^ 2 = M := by
    rw [← hM, eval_def, hb]
  rw [hgb, hdet, ← hev]
  calc
    (f.a * m ^ 2 + 2 * b * m * n + f.c * n ^ 2) * (f.a * ν ^ 2 - 2 * b * μ * ν + f.c * μ ^ 2)
        = (μ * (b * m + f.c * n) - ν * (f.a * m + b * n)) ^ 2 -
            (b ^ 2 - f.a * f.c) * (μ * m + ν * n) ^ 2 := by ring
    _ = (μ * (b * m + f.c * n) - ν * (f.a * m + b * n)) ^ 2 - (b ^ 2 - f.a * f.c) := by
          rw [hbez, one_pow, mul_one]

/-- Section 1.1 Teorema 1.1 (`main.tex:88-91`): if `M` is represented by `(a, b, c)` at coprime
coordinates `(m, n)`, then `gaussDet f` is a quadratic residue modulo `M`. -/
theorem quadRes_gaussDet_of_coprime_eval {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {m n M : ℤ} (hcop : IsCoprime m n) (hM : f.eval m n = M) :
    IsQuadRes M (gaussDet f) := by
  obtain ⟨μ, ν, hbez⟩ := hcop
  let ϑ := μ * (gaussB f * m + f.c * n) - ν * (f.a * m + gaussB f * n)
  rw [isQuadRes_iff]
  refine ⟨ϑ, ?_⟩
  have hid := quadRes_identity_of_coprime_eval hf hM hbez
  rw [Int.modEq_iff_dvd]
  exact ⟨-(f.a * ν ^ 2 - 2 * gaussB f * μ * ν + f.c * μ ^ 2), by linear_combination hid⟩

/-- Section 1.1 Observation 1 (`main.tex:122-145`): two Bézout pairs `(μ, ν)` and `(μ', ν')`
for `(m, n)` produce roots differing by `(μ' ν - μ ν') * M`. -/
theorem reprRoot_sub_bezout {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {m n μ ν μ' ν' M : ℤ} (hM : f.eval m n = M) (h1 : μ * m + ν * n = 1)
    (h2 : μ' * m + ν' * n = 1) :
    (μ' * (gaussB f * m + f.c * n) - ν' * (f.a * m + gaussB f * n)) -
      (μ * (gaussB f * m + f.c * n) - ν * (f.a * m + gaussB f * n)) =
      (μ' * ν - μ * ν') * M := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have hev : f.a * m ^ 2 + 2 * b * m * n + f.c * n ^ 2 = M := by
    rw [← hM, eval_def, hb]
  have hdmu : μ' - μ = n * (μ' * ν - μ * ν') := by
    linear_combination -μ' * h1 + μ * h2
  have hdnu : ν' - ν = m * (μ * ν' - μ' * ν) := by
    linear_combination -ν' * h1 + ν * h2
  rw [hgb, ← hev]
  calc
    (μ' * (b * m + f.c * n) - ν' * (f.a * m + b * n)) -
        (μ * (b * m + f.c * n) - ν * (f.a * m + b * n))
        = (μ' - μ) * (b * m + f.c * n) - (ν' - ν) * (f.a * m + b * n) := by ring
    _ = n * (μ' * ν - μ * ν') * (b * m + f.c * n) -
          m * (μ * ν' - μ' * ν) * (f.a * m + b * n) := by rw [hdmu, hdnu]
    _ = (μ' * ν - μ * ν') * (f.a * m ^ 2 + 2 * b * m * n + f.c * n ^ 2) := by ring

/-- Any two Bézout choices yield congruent roots modulo `M`. -/
theorem bezout_root_modEq_reprRoot {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {m n μ ν M : ℤ} (hcop : IsCoprime m n) (hM : f.eval m n = M) (hbez : μ * m + ν * n = 1) :
    μ * (gaussB f * m + f.c * n) - ν * (f.a * m + gaussB f * n) ≡
      reprRoot f m n [ZMOD M] := by
  have hgcd : Int.gcdA m n * m + Int.gcdB m n * n = 1 := by
    have hg := Int.gcd_eq_gcd_ab m n
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hg
    linear_combination -hg
  have hsub := reprRoot_sub_bezout hf hM hgcd hbez
  rw [reprRoot_def, Int.modEq_iff_dvd]
  exact ⟨-(μ * Int.gcdB m n - Int.gcdA m n * ν), by linear_combination -hsub⟩

/-- Characterization of `BelongsToRoot` in terms of the canonical root `reprRoot f m n`. -/
theorem belongsToRoot_iff_reprRoot {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {m n ϑ M : ℤ} :
    BelongsToRoot f m n ϑ M ↔
      IsCoprime m n ∧ f.eval m n = M ∧ ϑ ≡ reprRoot f m n [ZMOD M] := by
  rw [belongsToRoot_def]
  constructor
  · rintro ⟨_, hcop, hM, μ, ν, hbez, hmod⟩
    exact ⟨hcop, hM, hmod.trans (bezout_root_modEq_reprRoot hf hcop hM hbez)⟩
  · rintro ⟨hcop, hM, hmod⟩
    have hgcd : Int.gcdA m n * m + Int.gcdB m n * n = 1 := by
      have hg := Int.gcd_eq_gcd_ab m n
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hg
      linear_combination -hg
    rw [reprRoot_def] at hmod
    exact ⟨hf, hcop, hM, Int.gcdA m n, Int.gcdB m n, hgcd, hmod⟩

/-! ### Containment, determinant divisibility, transitivity, and equivalence -/

/-- Section 1.1 eq. (1) consequence (`main.tex:172-176`): if `f` contains `f'`, then `gaussDet f`
divides `gaussDet f'` with a square quotient, so they do not have opposite signs. -/
theorem dvd_gaussDet_of_isContainedIn {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (h : IsContainedIn f' f) :
    ∃ k : ℤ, gaussDet f' = gaussDet f * k ^ 2 := by
  obtain ⟨M, rfl⟩ := isContainedIn_iff.mp h
  exact ⟨M.det, gaussDet_substForm M hf⟩

/-- Section 1.1 Observation 2 (`main.tex:177-179`): equivalent forms have equal determinants. -/
theorem gaussDet_eq_of_isEquiv {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (h : IsEquiv f f') : gaussDet f = gaussDet f' := by
  obtain ⟨h1, h2⟩ := isEquiv_iff.mp h
  obtain ⟨k₁, hk₁⟩ := dvd_gaussDet_of_isContainedIn hf h1
  have hf' : IsGaussForm f' := by
    obtain ⟨M, rfl⟩ := isContainedIn_iff.mp h1
    exact isGaussForm_substForm M hf
  obtain ⟨k₂, hk₂⟩ := dvd_gaussDet_of_isContainedIn hf' h2
  rcases eq_or_ne (gaussDet f) 0 with hd | hd
  · rw [hd, zero_mul] at hk₁
    rw [hd, hk₁]
  · rw [hk₁] at hk₂
    have hprod : gaussDet f * (1 - k₁ ^ 2 * k₂ ^ 2) = 0 := by
      linear_combination hk₂
    have hsq : k₁ ^ 2 * k₂ ^ 2 = 1 := by
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact (hd h0).elim
      · linarith
    have hk1_sq : k₁ ^ 2 = 1 := by
      have hk1nn : 0 ≤ k₁ ^ 2 := sq_nonneg k₁
      have hk2nn : 0 ≤ k₂ ^ 2 := sq_nonneg k₂
      rcases eq_or_ne (k₂ ^ 2) 0 with h0 | h0
      · rw [h0, mul_zero] at hsq
        norm_num at hsq
      · have hk2ge : 1 ≤ k₂ ^ 2 := by omega
        have hle : k₁ ^ 2 ≤ 1 := by nlinarith
        have hge : 1 ≤ k₁ ^ 2 := by
          by_contra! hlt
          have h0' : k₁ ^ 2 = 0 := by omega
          rw [h0', zero_mul] at hsq
          norm_num at hsq
        omega
    rw [hk₁, hk1_sq, mul_one]

/-- Reflexivity of containment. -/
theorem IsContainedIn.refl (f : BinaryQuadraticForm ℤ) : IsContainedIn f f :=
  isContainedIn_iff.mpr ⟨1, substForm_one f⟩

/-- Section 1.1 Teorema 1.2 (`main.tex:192-194`): containment is transitive. -/
theorem IsContainedIn.trans {f f' f'' : BinaryQuadraticForm ℤ}
    (h₁ : IsContainedIn f' f) (h₂ : IsContainedIn f'' f') : IsContainedIn f'' f := by
  obtain ⟨M₁, rfl⟩ := isContainedIn_iff.mp h₁
  obtain ⟨M₂, rfl⟩ := isContainedIn_iff.mp h₂
  exact isContainedIn_iff.mpr ⟨M₁ * M₂, (substForm_mul M₁ M₂ f).symm⟩

/-- Reflexivity of proper containment. -/
theorem IsProperlyContainedIn.refl (f : BinaryQuadraticForm ℤ) : IsProperlyContainedIn f f :=
  isProperlyContainedIn_iff.mpr ⟨1, by simp, substForm_one f⟩

/-- Transitivity of proper containment. -/
theorem IsProperlyContainedIn.trans {f f' f'' : BinaryQuadraticForm ℤ}
    (h₁ : IsProperlyContainedIn f' f) (h₂ : IsProperlyContainedIn f'' f') :
    IsProperlyContainedIn f'' f := by
  obtain ⟨M₁, hdet₁, rfl⟩ := isProperlyContainedIn_iff.mp h₁
  obtain ⟨M₂, hdet₂, rfl⟩ := isProperlyContainedIn_iff.mp h₂
  exact isProperlyContainedIn_iff.mpr
    ⟨M₁ * M₂, by rw [Matrix.det_mul]; exact mul_pos hdet₁ hdet₂, (substForm_mul M₁ M₂ f).symm⟩

/-- Two improper containments compose to a proper containment. -/
theorem IsImproperlyContainedIn.trans_proper {f f' f'' : BinaryQuadraticForm ℤ}
    (h₁ : IsImproperlyContainedIn f' f) (h₂ : IsImproperlyContainedIn f'' f') :
    IsProperlyContainedIn f'' f := by
  obtain ⟨M₁, hdet₁, rfl⟩ := isImproperlyContainedIn_iff.mp h₁
  obtain ⟨M₂, hdet₂, rfl⟩ := isImproperlyContainedIn_iff.mp h₂
  exact isProperlyContainedIn_iff.mpr
    ⟨M₁ * M₂, by rw [Matrix.det_mul]; exact mul_pos_of_neg_of_neg hdet₁ hdet₂,
      (substForm_mul M₁ M₂ f).symm⟩

/-- Reflexivity of equivalence. -/
theorem IsEquiv.refl (f : BinaryQuadraticForm ℤ) : IsEquiv f f :=
  isEquiv_iff.mpr ⟨IsContainedIn.refl f, IsContainedIn.refl f⟩

/-- Symmetry of equivalence. -/
theorem IsEquiv.symm {f f' : BinaryQuadraticForm ℤ} (h : IsEquiv f f') : IsEquiv f' f :=
  isEquiv_iff.mpr ⟨(isEquiv_iff.mp h).2, (isEquiv_iff.mp h).1⟩

/-- Transitivity of equivalence. -/
theorem IsEquiv.trans {f f' f'' : BinaryQuadraticForm ℤ}
    (h₁ : IsEquiv f f') (h₂ : IsEquiv f' f'') : IsEquiv f f'' :=
  isEquiv_iff.mpr
    ⟨(isEquiv_iff.mp h₁).1.trans (isEquiv_iff.mp h₂).1,
      (isEquiv_iff.mp h₂).2.trans (isEquiv_iff.mp h₁).2⟩

/-- Reflexivity of proper equivalence. -/
theorem IsProperlyEquiv.refl (f : BinaryQuadraticForm ℤ) : IsProperlyEquiv f f :=
  isProperlyEquiv_iff.mpr ⟨IsProperlyContainedIn.refl f, IsProperlyContainedIn.refl f⟩

/-- Symmetry of proper equivalence. -/
theorem IsProperlyEquiv.symm {f f' : BinaryQuadraticForm ℤ}
    (h : IsProperlyEquiv f f') : IsProperlyEquiv f' f :=
  isProperlyEquiv_iff.mpr ⟨(isProperlyEquiv_iff.mp h).2, (isProperlyEquiv_iff.mp h).1⟩

/-- Transitivity of proper equivalence. -/
theorem IsProperlyEquiv.trans {f f' f'' : BinaryQuadraticForm ℤ}
    (h₁ : IsProperlyEquiv f f') (h₂ : IsProperlyEquiv f' f'') : IsProperlyEquiv f f'' :=
  isProperlyEquiv_iff.mpr
    ⟨(isProperlyEquiv_iff.mp h₁).1.trans (isProperlyEquiv_iff.mp h₂).1,
      (isProperlyEquiv_iff.mp h₂).2.trans (isProperlyEquiv_iff.mp h₁).2⟩

/-- Symmetry of improper equivalence. -/
theorem IsImproperlyEquiv.symm {f f' : BinaryQuadraticForm ℤ}
    (h : IsImproperlyEquiv f f') : IsImproperlyEquiv f' f :=
  isImproperlyEquiv_iff.mpr ⟨(isImproperlyEquiv_iff.mp h).2, (isImproperlyEquiv_iff.mp h).1⟩

/-- Section 1.1 Observation 3 (`main.tex:196-198`): for non-degenerate equivalent forms
(`gaussDet f ≠ 0`), every transformation witnessing containment between them satisfies
`(α δ - β γ)² = 1` (hence `1` if proper and `-1` if improper). -/
theorem det_sq_eq_one_of_isEquiv {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f ≠ 0) (heq : IsEquiv f f') {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : substForm M f = f') : M.det ^ 2 = 1 := by
  have hd : gaussDet f = gaussDet f' := gaussDet_eq_of_isEquiv hf heq
  have hsc : gaussDet f' = gaussDet f * M.det ^ 2 := by
    rw [← hM]
    exact gaussDet_substForm M hf
  rw [← hd] at hsc
  have hmul : gaussDet f * (M.det ^ 2 - 1) = 0 := by
    linear_combination -hsc
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact (hdet h0).elim
  · linarith

/-- Counterexample showing Observation 3 fails when `gaussDet f = 0`: `gaussForm 1 0 0` is
properly equivalent to itself via `diag(1, 2)`, whose determinant squared is `4 ≠ 1`. -/
theorem not_det_sq_eq_one_of_isEquiv_det_zero :
    ∃ (f : BinaryQuadraticForm ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ),
      IsGaussForm f ∧ gaussDet f = 0 ∧ IsEquiv f f ∧ substForm M f = f ∧
        0 < M.det ∧ M.det ^ 2 ≠ 1 := by
  refine ⟨gaussForm 1 0 0, !![1, 0; 0, 2], isGaussForm_gaussForm 1 0 0, by simp,
    IsEquiv.refl _, ?_, by decide, by decide⟩
  ext <;> simp [substForm_gaussForm]

/-- For non-degenerate Gauss forms (`gaussDet f ≠ 0`), proper equivalence is identical to lying
in the same `SL(2, ℤ)`-orbit. -/
theorem isProperlyEquiv_iff_exists_specialLinearGroup {f f' : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hdet : gaussDet f ≠ 0) :
    IsProperlyEquiv f f' ↔ ∃ γ : SL(2, ℤ), γ • f = f' := by
  constructor
  · intro heq
    have h1 := (isProperlyEquiv_iff.mp heq).1
    have h2 := (isProperlyEquiv_iff.mp heq).2
    obtain ⟨M, hpos, hM⟩ := isProperlyContainedIn_iff.mp h1
    obtain ⟨N, _, hN⟩ := isProperlyContainedIn_iff.mp h2
    have hsq : M.det ^ 2 = 1 :=
      det_sq_eq_one_of_isEquiv hf hdet
        (isEquiv_iff.mpr ⟨isContainedIn_iff.mpr ⟨M, hM⟩, isContainedIn_iff.mpr ⟨N, hN⟩⟩) hM
    have hdet1 : M.det = 1 := by nlinarith
    let γ : SL(2, ℤ) := ⟨M, hdet1⟩
    refine ⟨γ⁻¹, ?_⟩
    rw [← substForm_coe_specialLinearGroup]
    exact hM
  · rintro ⟨γ, rfl⟩
    rw [isProperlyEquiv_iff]
    refine ⟨isProperlyContainedIn_iff.mpr
        ⟨((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), ?_, ?_⟩,
      isProperlyContainedIn_iff.mpr ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ), ?_, ?_⟩⟩
    · simp [Matrix.det_adjugate, Matrix.SpecialLinearGroup.det_coe]
    · rw [substForm_coe_specialLinearGroup, inv_inv]
    · simp [Matrix.SpecialLinearGroup.det_coe]
    · rw [substForm_coe_specialLinearGroup, inv_smul_smul]

/-- For non-degenerate Gauss forms (`gaussDet f ≠ 0`), Gauss equivalence `IsEquiv f f'` coincides
with `TauCeti.BinaryQuadraticForm.IsImproperlyEquiv f' f` (`GL(2, ℤ)`-orbit). -/
theorem isEquiv_iff_tauCeti_isImproperlyEquiv {f f' : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hdet : gaussDet f ≠ 0) :
    IsEquiv f f' ↔ TauCeti.BinaryQuadraticForm.IsImproperlyEquiv f' f := by
  constructor
  · intro heq
    obtain ⟨M, hM⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq).1
    have hsq : M.det ^ 2 = 1 := det_sq_eq_one_of_isEquiv hf hdet heq hM
    have hmul_adj : M.adjugate * (M.det • M) = 1 := by
      rw [Matrix.mul_smul, Matrix.adjugate_mul, smul_smul, ← sq, hsq, one_smul]
    have h_adj_mul : (M.det • M) * M.adjugate = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_adjugate, smul_smul, ← sq, hsq, one_smul]
    let g : GL (Fin 2) ℤ := ⟨M.adjugate, M.det • M, hmul_adj, h_adj_mul⟩
    refine (TauCeti.BinaryQuadraticForm.isImproperlyEquiv_iff f' f).mpr ⟨g, ?_⟩
    rw [glUntwistedAct_def, ← hM, substForm_def]
  · rintro h
    obtain ⟨g, rfl⟩ := (TauCeti.BinaryQuadraticForm.isImproperlyEquiv_iff _ f).mp h
    have hg_mat : ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
        M.adjugate = (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      refine ⟨(g : Matrix (Fin 2) (Fin 2) ℤ).adjugate, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    obtain ⟨M, hM⟩ := hg_mat
    have hinv_mat : ∃ N : Matrix (Fin 2) (Fin 2) ℤ,
        N.adjugate = ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
      refine ⟨((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).adjugate, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    obtain ⟨N, hN⟩ := hinv_mat
    rw [isEquiv_iff]
    refine ⟨isContainedIn_iff.mpr ⟨M, ?_⟩, isContainedIn_iff.mpr ⟨N, ?_⟩⟩
    · rw [substForm_def, hM, glUntwistedAct_def]
    · rw [substForm_def, hN, ← glUntwistedAct_def, ← mul_glUntwistedAct, inv_mul_cancel,
        one_glUntwistedAct]

/-- For non-degenerate Gauss forms (`gaussDet f ≠ 0`), Gauss improper equivalence `IsImproperlyEquiv
f f'` holds iff there exists a matrix `M` of determinant `-1` with `substForm M f = f'`. -/
theorem isImproperlyEquiv_iff_det_neg_one {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f ≠ 0) :
    IsImproperlyEquiv f f' ↔
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = -1 ∧ substForm M f = f' := by
  constructor
  · intro heq
    have h1 := (isImproperlyEquiv_iff.mp heq).1
    have h2 := (isImproperlyEquiv_iff.mp heq).2
    obtain ⟨M, hneg, hM⟩ := isImproperlyContainedIn_iff.mp h1
    obtain ⟨N, _, hN⟩ := isImproperlyContainedIn_iff.mp h2
    have hsq : M.det ^ 2 = 1 :=
      det_sq_eq_one_of_isEquiv hf hdet
        (isEquiv_iff.mpr ⟨isContainedIn_iff.mpr ⟨M, hM⟩, isContainedIn_iff.mpr ⟨N, hN⟩⟩) hM
    exact ⟨M, by nlinarith, hM⟩
  · rintro ⟨M, hdetM, rfl⟩
    have hMinv : (-M.adjugate).det = -1 := by
      simp [Matrix.det_neg, Matrix.det_adjugate, hdetM]
    rw [isImproperlyEquiv_iff]
    refine ⟨isImproperlyContainedIn_iff.mpr ⟨M, by omega, rfl⟩,
      isImproperlyContainedIn_iff.mpr ⟨-M.adjugate, by omega, ?_⟩⟩
    rw [substForm_mul]
    have hprod : M * (-M.adjugate) = 1 := by
      rw [mul_neg, Matrix.mul_adjugate, hdetM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hprod, substForm_one]

/-- Section 1.1 Exemplo 1.1 (`main.tex:200-203`): `(-13, -6, -2)` and `(2, -4, 3)` are properly
equivalent. -/
theorem ex_1_1_isProperlyEquiv :
    IsProperlyEquiv (gaussForm 2 (-4) 3) (gaussForm (-13) (-6) (-2)) := by
  rw [isProperlyEquiv_iff]
  refine ⟨isProperlyContainedIn_iff.mpr ⟨!![2, 1; 3, 2], by decide, ?_⟩,
    isProperlyContainedIn_iff.mpr ⟨!![2, -1; -3, 2], by decide, ?_⟩⟩ <;>
    (ext <;> simp [substForm_gaussForm])

/-! ### Opposite forms and equivalences (`main.tex:205-214`) -/

/-- `(c, -b, a)` is properly equivalent to `(a, b, c)` (`main.tex:205, 207`). -/
theorem isProperlyEquiv_swap_neg (a b c : ℤ) :
    IsProperlyEquiv (gaussForm a b c) (gaussForm c (-b) a) := by
  rw [isProperlyEquiv_iff]
  refine ⟨isProperlyContainedIn_iff.mpr ⟨!![0, -1; 1, 0], by decide, ?_⟩,
    isProperlyContainedIn_iff.mpr ⟨!![0, 1; -1, 0], by decide, ?_⟩⟩ <;>
    (ext <;> simp [substForm_gaussForm])

/-- `(a, -b, c)` (the opposite form) is improperly equivalent to `(a, b, c)`
(`main.tex:205, 209`). -/
theorem isImproperlyEquiv_opposite (a b c : ℤ) :
    IsImproperlyEquiv (gaussForm a b c) (gaussForm a (-b) c) := by
  rw [isImproperlyEquiv_iff]
  refine ⟨isImproperlyContainedIn_iff.mpr ⟨!![1, 0; 0, -1], by decide, ?_⟩,
    isImproperlyContainedIn_iff.mpr ⟨!![1, 0; 0, -1], by decide, ?_⟩⟩ <;>
    (ext <;> simp [substForm_gaussForm])

/-- `(c, b, a)` is improperly equivalent to `(a, b, c)` (`main.tex:205, 211`). -/
theorem isImproperlyEquiv_swap (a b c : ℤ) :
    IsImproperlyEquiv (gaussForm a b c) (gaussForm c b a) := by
  rw [isImproperlyEquiv_iff]
  refine ⟨isImproperlyContainedIn_iff.mpr ⟨!![0, 1; 1, 0], by decide, ?_⟩,
    isImproperlyContainedIn_iff.mpr ⟨!![0, 1; 1, 0], by decide, ?_⟩⟩ <;>
    (ext <;> simp [substForm_gaussForm])

private theorem isProperlyEquiv_gaussForm_zero_det {g : BinaryQuadraticForm ℤ}
    (hg : IsGaussForm g) (hd : gaussDet g = 0) (hne : g ≠ 0) :
    ∃ k : ℤ, k ≠ 0 ∧ IsProperlyEquiv g (gaussForm k 0 0) := by
  by_cases ha : g.a = 0
  · have hb : gaussB g = 0 := by
      have hsq : gaussB g ^ 2 = 0 := by
        have hdef := gaussDet_def g
        rw [hd, ha, zero_mul, sub_zero] at hdef
        exact hdef.symm
      exact sq_eq_zero_iff.mp hsq
    have hc : g.c ≠ 0 := by
      intro hc0
      apply hne
      have hr : gaussForm g.a (gaussB g) g.c = g := gaussForm_reconstruct hg
      rw [ha, hb, hc0] at hr
      ext <;> simp [← hr]
    refine ⟨g.c, hc, ?_⟩
    have hg_eq : g = gaussForm 0 0 g.c := by
      calc
        g = gaussForm g.a (gaussB g) g.c := (gaussForm_reconstruct hg).symm
        _ = gaussForm 0 0 g.c := by rw [ha, hb]
    have hsw := isProperlyEquiv_swap_neg 0 0 g.c
    rw [neg_zero, ← hg_eq] at hsw
    exact hsw
  · set d : ℤ := (Int.gcd g.a (gaussB g) : ℤ)
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hgcd0 : Int.gcd g.a (gaussB g) = 0 := Int.ofNat.inj hd0
      exact ha (Int.gcd_eq_zero_iff.mp hgcd0).1
    have hdvd_a : d ∣ g.a := Int.gcd_dvd_left g.a (gaussB g)
    have hdvd_b : d ∣ gaussB g := Int.gcd_dvd_right g.a (gaussB g)
    set u : ℤ := g.a / d
    set v : ℤ := gaussB g / d
    have ha_eq : g.a = d * u := (Int.mul_ediv_cancel' hdvd_a).symm
    have hb_eq : gaussB g = d * v := (Int.mul_ediv_cancel' hdvd_b).symm
    let α := Int.gcdA g.a (gaussB g)
    let β := Int.gcdB g.a (gaussB g)
    have hbez : u * α + v * β = 1 := by
      have hgcd := Int.gcd_eq_gcd_ab g.a (gaussB g)
      change d = g.a * α + gaussB g * β at hgcd
      rw [ha_eq, hb_eq] at hgcd
      have hmul : d * (u * α + v * β) = d * 1 := by linear_combination -hgcd
      exact Int.eq_of_mul_eq_mul_left hd_ne hmul
    have hu_ne : u ≠ 0 := fun hu0 ↦ ha (by rw [ha_eq, hu0, mul_zero])
    have huc : u * g.c = d * v ^ 2 := by
      have hdef := gaussDet_def g
      rw [hd, ha_eq, hb_eq] at hdef
      have hmul : d * (u * g.c) = d * (d * v ^ 2) := by linear_combination hdef
      exact Int.eq_of_mul_eq_mul_left hd_ne hmul
    have hcop : IsCoprime u v := ⟨α, β, by linear_combination hbez⟩
    have hu_dvd_d : u ∣ d := by
      have hdvd : u ∣ d * v ^ 2 := ⟨g.c, huc.symm⟩
      exact (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right hdvd
    obtain ⟨k, hk⟩ := hu_dvd_d
    have hk_ne : k ≠ 0 := fun hk0 ↦ hd_ne (by rw [hk, hk0, mul_zero])
    have ha_k : g.a = k * u ^ 2 := by rw [ha_eq, hk]; ring
    have hb_k : gaussB g = k * u * v := by rw [hb_eq, hk]; ring
    have hc_k : g.c = k * v ^ 2 := by
      have hmul : u * g.c = u * (k * v ^ 2) := by rw [huc, hk]; ring
      exact Int.eq_of_mul_eq_mul_left hu_ne hmul
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![u, v; -β, α]
    have hMdet : M.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination hbez
    have hMg : substForm M (gaussForm k 0 0) = g := by
      rw [← gaussForm_reconstruct hg, ha_k, hb_k, hc_k]
      ext <;> simp [M, substForm_gaussForm]
    have hMadj_det : M.adjugate.det = 1 := by simp [Matrix.det_adjugate, hMdet]
    have hMadj_g : substForm M.adjugate g = gaussForm k 0 0 := by
      rw [← hMg, substForm_mul, Matrix.mul_adjugate, hMdet, one_smul, substForm_one]
    refine ⟨k, hk_ne, ?_⟩
    rw [isProperlyEquiv_iff]
    exact ⟨isProperlyContainedIn_iff.mpr ⟨M.adjugate, by omega, hMadj_g⟩,
      isProperlyContainedIn_iff.mpr ⟨M, by omega, hMg⟩⟩

/-- Dichotomy (`main.tex:213`): any form equivalent to `f` is properly equivalent either to `f`
or to its opposite `f.reflected`. -/
theorem isEquiv_dichotomy {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (heq : IsEquiv f f') :
    IsProperlyEquiv f f' ∨ IsProperlyEquiv f.reflected f' := by
  by_cases hdet : gaussDet f = 0
  · obtain ⟨M₁, hM₁⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq).1
    obtain ⟨M₂, hM₂⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq).2
    have hf' : IsGaussForm f' := hM₁ ▸ isGaussForm_substForm M₁ hf
    have hdet' : gaussDet f' = 0 := (gaussDet_eq_of_isEquiv hf heq).symm.trans hdet
    by_cases hf0 : f = 0
    · have hf'0 : f' = 0 := by
        rw [← hM₁, hf0]
        ext <;> simp
      rw [hf0, hf'0]
      exact Or.inl (IsProperlyEquiv.refl 0)
    · have hf'0 : f' ≠ 0 := by
        intro h0
        apply hf0
        rw [← hM₂, h0]
        ext <;> simp
      obtain ⟨k, hk0, hfk⟩ := isProperlyEquiv_gaussForm_zero_det hf hdet hf0
      obtain ⟨k', hk'0, hf'k'⟩ := isProperlyEquiv_gaussForm_zero_det hf' hdet' hf'0
      have hprop_to_equiv : ∀ {g₁ g₂ : BinaryQuadraticForm ℤ},
          IsProperlyEquiv g₁ g₂ → IsEquiv g₁ g₂ := by
        intro g₁ g₂ hg
        obtain ⟨M, _, hM⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp hg).1
        obtain ⟨N, _, hN⟩ := isProperlyContainedIn_iff.mp (isProperlyEquiv_iff.mp hg).2
        exact isEquiv_iff.mpr ⟨isContainedIn_iff.mpr ⟨M, hM⟩, isContainedIn_iff.mpr ⟨N, hN⟩⟩
      have heq_kk' : IsEquiv (gaussForm k 0 0) (gaussForm k' 0 0) :=
        (hprop_to_equiv hfk).symm.trans (heq.trans (hprop_to_equiv hf'k'))
      obtain ⟨A, hA⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq_kk').1
      obtain ⟨B, hB⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq_kk').2
      have hxy : k' * B 0 0 ^ 2 = k := by
        have h := congrArg (fun q : BinaryQuadraticForm ℤ ↦ q.eval 1 0) hB
        simpa [substForm_eval] using h
      have hx'y' : k * A 0 0 ^ 2 = k' := by
        have h := congrArg (fun q : BinaryQuadraticForm ℤ ↦ q.eval 1 0) hA
        simpa [substForm_eval] using h
      have hprod : k * (A 0 0 * B 0 0) ^ 2 = k := by
        calc
          k * (A 0 0 * B 0 0) ^ 2 = k * A 0 0 ^ 2 * B 0 0 ^ 2 := by ring
          _ = k' * B 0 0 ^ 2 := by rw [hx'y']
          _ = k := hxy
      have hsq : (A 0 0 * B 0 0) ^ 2 = 1 := by
        have h0 : k * ((A 0 0 * B 0 0) ^ 2 - 1) = 0 := by linear_combination hprod
        rcases mul_eq_zero.mp h0 with hk_zero | h1
        · exact (hk0 hk_zero).elim
        · linarith
      have hx2 : B 0 0 ^ 2 = 1 := by
        have hA0 : A 0 0 ≠ 0 := fun h ↦ by simp [h] at hsq
        have hA1 : 1 ≤ A 0 0 ^ 2 := by
          have : A 0 0 ≤ -1 ∨ 1 ≤ A 0 0 := by omega
          rcases this with h | h <;> nlinarith
        have hxnn : 0 ≤ B 0 0 ^ 2 := sq_nonneg (B 0 0)
        have hmul_sq : A 0 0 ^ 2 * B 0 0 ^ 2 = 1 := by linear_combination hsq
        nlinarith
      have hkk' : k = k' := by rw [← hxy, hx2, mul_one]
      rw [hkk'] at hfk
      exact Or.inl (hfk.trans hf'k'.symm)
  · obtain ⟨M, hM⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq).1
    have hsq : M.det ^ 2 = 1 := det_sq_eq_one_of_isEquiv hf hdet heq hM
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left
      have hinv : M.adjugate.det = 1 := by
        simp [Matrix.det_adjugate, h1]
      rw [isProperlyEquiv_iff]
      refine ⟨isProperlyContainedIn_iff.mpr ⟨M, by omega, hM⟩,
        isProperlyContainedIn_iff.mpr ⟨M.adjugate, by omega, ?_⟩⟩
      rw [← hM, substForm_mul, Matrix.mul_adjugate, h1, one_smul, substForm_one]
    · right
      obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
      have hf1 : f = gaussForm f.a b f.c := by
        ext <;> simp [gaussForm_def, hb]
      have hf2 : f.reflected = gaussForm f.a (-b) f.c := by
        ext <;> simp [gaussForm_def, hb]
      have href0 : IsImproperlyEquiv (gaussForm f.a b f.c) (gaussForm f.a (-b) f.c) :=
        isImproperlyEquiv_opposite f.a b f.c
      have href : IsImproperlyEquiv f f.reflected := by
        rwa [← hf1, ← hf2] at href0
      have himp : IsImproperlyEquiv f f' :=
        (isImproperlyEquiv_iff_det_neg_one hf hdet).mpr ⟨M, h1, hM⟩
      rw [isProperlyEquiv_iff]
      exact ⟨(isImproperlyEquiv_iff.mp href).2.trans_proper (isImproperlyEquiv_iff.mp himp).1,
        (isImproperlyEquiv_iff.mp himp).2.trans_proper (isImproperlyEquiv_iff.mp href).1⟩

/-- Containment dichotomy (`main.tex:213`, second sentence): any non-degenerate form `f'`
(`gaussDet f' ≠ 0`) contained in a Gauss form `f` is properly contained either in `f` or in its
opposite `f.reflected`. -/
theorem isContainedIn_dichotomy {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet' : gaussDet f' ≠ 0) (hcont : IsContainedIn f' f) :
    IsProperlyContainedIn f' f ∨ IsProperlyContainedIn f' f.reflected := by
  obtain ⟨M, hM⟩ := isContainedIn_iff.mp hcont
  have hd : gaussDet f' = gaussDet f * M.det ^ 2 := by rw [← hM, gaussDet_substForm M hf]
  have hM0 : M.det ≠ 0 := fun h0 ↦ hdet' (by rw [hd, h0, zero_pow two_ne_zero, mul_zero])
  rcases lt_or_gt_of_ne hM0 with hneg | hpos
  · right
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    have hS : substForm S f.reflected = f := by
      ext <;> simp [S, substForm_a, substForm_b, substForm_c]
    have hSdet : S.det = -1 := by rw [Matrix.det_fin_two]; simp [S]
    refine isProperlyContainedIn_iff.mpr ⟨S * M, ?_, ?_⟩
    · rw [Matrix.det_mul, hSdet]; linarith
    · rw [← substForm_mul, hS, hM]
  · exact Or.inl (isProperlyContainedIn_iff.mpr ⟨M, hpos, hM⟩)

/-- Counterexample showing `gaussDet f' ≠ 0` is required in `isContainedIn_dichotomy`
(`main.tex:213`): `gaussForm 1 0 0` is contained in `gaussForm 1 0 1` via `diag(1, 0)`, yet is
not properly contained in `gaussForm 1 0 1` or its opposite. -/
theorem not_isProperlyContainedIn_of_det_zero :
    let f := gaussForm 1 0 1
    let f' := gaussForm 1 0 0
    IsContainedIn f' f ∧ ¬ IsProperlyContainedIn f' f ∧
      ¬ IsProperlyContainedIn f' f.reflected := by
  intro f f'
  have h1 : IsContainedIn f' f := by
    refine isContainedIn_iff.mpr ⟨!![1, 0; 0, 0], ?_⟩
    ext <;> simp [f, f', substForm_gaussForm]
  have hneg : ∀ g : BinaryQuadraticForm ℤ, IsGaussForm g → gaussDet g = -1 →
      ¬ IsProperlyContainedIn f' g := by
    intro g hg hdg hprop
    obtain ⟨M, hMpos, hMeq⟩ := isProperlyContainedIn_iff.mp hprop
    have hd : gaussDet f' = gaussDet g * M.det ^ 2 := by rw [← hMeq, gaussDet_substForm M hg]
    have hsq : 0 < M.det ^ 2 := sq_pos_of_pos hMpos
    have h0 : gaussDet f' = 0 := by simp [f']
    nlinarith
  exact ⟨h1, hneg f (isGaussForm_gaussForm 1 0 1) (by simp [f]),
    hneg f.reflected (by rw [isGaussForm_iff]; simp [f]) (by simp [f, gaussDet_def, gaussB_def])⟩

/-- Left-containment dichotomy (`main.tex:213`): any non-degenerate Gauss form `f`
(`gaussDet f ≠ 0`) implied by a Gauss form `f'` (`IsContainedIn f f'`) is properly
contained in `f'`, or its opposite `f.reflected` is properly contained in `f'`. -/
theorem isContainedIn_left_dichotomy {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : gaussDet f ≠ 0) (hcont : IsContainedIn f f') :
    IsProperlyContainedIn f f' ∨ IsProperlyContainedIn f.reflected f' := by
  obtain ⟨M, hM⟩ := isContainedIn_iff.mp hcont
  have hM0 : M.det ≠ 0 := by
    intro h0
    have hd : 4 * gaussDet f = f'.discrim * M.det ^ 2 := by
      rw [four_mul_gaussDet_eq_discrim hf, ← hM, substForm_def, discrim_adjAct,
        Matrix.det_adjugate]
      have hn : Fintype.card (Fin 2) - 1 = 1 := by decide
      simp only [hn, pow_one]
      ring
    rw [h0, zero_pow two_ne_zero, mul_zero] at hd
    exact hdet (by omega)
  rcases lt_or_gt_of_ne hM0 with hneg | hpos
  · right
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    have hS : substForm S f = f.reflected := by
      ext <;> simp [S, substForm_a, substForm_b, substForm_c]
    have hSdet : S.det = -1 := by rw [Matrix.det_fin_two]; simp [S]
    refine isProperlyContainedIn_iff.mpr ⟨M * S, ?_, ?_⟩
    · rw [Matrix.det_mul, hSdet]; linarith
    · rw [← substForm_mul, hM, hS]
  · exact Or.inl (isProperlyContainedIn_iff.mpr ⟨M, hpos, hM⟩)

/-! ### Contiguous forms and inheritance of representations (Obs. 4, Thm. 3, Obs. 5) -/

/-- Section 1.1 Observation 4 (`main.tex:223-224`): contiguous forms with `f₁.c ≠ 0` are
properly equivalent. -/
theorem IsContiguous.isProperlyEquiv {f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hf₂ : IsGaussForm f₂) (hc : f₁.c ≠ 0) (hcont : IsContiguous f₁ f₂) :
    IsProperlyEquiv f₁ f₂ := by
  obtain ⟨_, _, hdet, hca, hmod⟩ := isContiguous_iff.mp hcont
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hb2 : gaussB f₂ = -gaussB f₁ - f₁.c * k := by linarith
  have hc2 : f₂.c = f₁.a + 2 * gaussB f₁ * k + f₁.c * k ^ 2 := by
    have hd1 : gaussDet f₁ = gaussB f₁ ^ 2 - f₁.a * f₁.c := gaussDet_def f₁
    have hd2 : gaussDet f₂ = gaussB f₂ ^ 2 - f₂.a * f₂.c := gaussDet_def f₂
    have heq : f₁.c * f₂.c = f₁.c * (f₁.a + 2 * gaussB f₁ * k + f₁.c * k ^ 2) := by
      rw [hd1, hd2, ← hca, hb2] at hdet
      linear_combination hdet
    exact Int.eq_of_mul_eq_mul_left hc heq
  have hf1_eq : substForm !![0, -1; 1, -k] f₁ = f₂ := by
    rw [← gaussForm_reconstruct hf₁, ← gaussForm_reconstruct hf₂]
    ext <;> simp [substForm_gaussForm, hca, hb2, hc2]; ring
  have hf2_eq : substForm !![-k, 1; -1, 0] f₂ = f₁ := by
    rw [← hf1_eq, substForm_mul]
    have hm : !![(0 : ℤ), -1; 1, -k] * !![-k, 1; -1, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hm, substForm_one]
  have hdet1 : (!![(0 : ℤ), -1; 1, -k]).det = 1 := by rw [Matrix.det_fin_two]; simp
  have hdet2 : (!![(-k : ℤ), 1; -1, 0]).det = 1 := by rw [Matrix.det_fin_two]; simp
  rw [isProperlyEquiv_iff]
  exact ⟨isProperlyContainedIn_iff.mpr ⟨!![0, -1; 1, -k], by omega, hf1_eq⟩,
    isProperlyContainedIn_iff.mpr ⟨!![-k, 1; -1, 0], by omega, hf2_eq⟩⟩

/-- Counterexample showing `f₁.c ≠ 0` is required in Observation 4: `(1, 1, 0)` and `(0, -1, 2)`
are contiguous of determinant `1` yet inequivalent (every value of `(0, -1, 2)` is even, while
`(1, 1, 0)` represents `1`). -/
theorem not_isEquiv_of_isContiguous_c_zero :
    ∃ f₁ f₂ : BinaryQuadraticForm ℤ,
      IsGaussForm f₁ ∧ IsGaussForm f₂ ∧ IsContiguous f₁ f₂ ∧ ¬ IsEquiv f₁ f₂ := by
  refine ⟨gaussForm 1 1 0, gaussForm 0 (-1) 2, isGaussForm_gaussForm _ _ _,
    isGaussForm_gaussForm _ _ _, ?_, ?_⟩
  · simp [isContiguous_iff, Int.ModEq]
  · intro heq
    obtain ⟨M, hM⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq).2
    have h1 : (substForm M (gaussForm 0 (-1) 2)).eval 1 0 = 1 := by
      rw [hM]
      simp
    rw [substForm_eval] at h1
    simp only [gaussForm_eval] at h1
    have h2 : (2 : ℤ) ∣ 1 := ⟨-(M 0 0 * M 1 0) + M 1 0 ^ 2, by linarith⟩
    omega

/-- Section 1.1 Teorema 1.3 (`main.tex:227-241`): if `f` contains `f'`, every value represented by
`f'` is also represented by `f`. -/
theorem exists_eval_eq_of_isContainedIn {f f' : BinaryQuadraticForm ℤ}
    (h : IsContainedIn f' f) {M : ℤ} (hrep : ∃ m n : ℤ, f'.eval m n = M) :
    ∃ x y : ℤ, f.eval x y = M := by
  obtain ⟨A, rfl⟩ := isContainedIn_iff.mp h
  obtain ⟨m, n, rfl⟩ := hrep
  exact ⟨A 0 0 * m + A 0 1 * n, A 1 0 * m + A 1 1 * n, (substForm_eval A f m n).symm⟩

/-- Section 1.1 Observation 5 (`main.tex:244-246`): equivalent forms represent the exact same
integers. -/
theorem exists_eval_eq_iff_of_isEquiv {f f' : BinaryQuadraticForm ℤ} (h : IsEquiv f f')
    (M : ℤ) :
    (∃ x y : ℤ, f.eval x y = M) ↔ (∃ x y : ℤ, f'.eval x y = M) :=
  ⟨exists_eval_eq_of_isContainedIn (isEquiv_iff.mp h).2,
    exists_eval_eq_of_isContainedIn (isEquiv_iff.mp h).1⟩

/-! ### Invariance of representation roots under equivalence (Thm. 1.4 & Thm. 1.5) -/

/-- Section 1.1 Teorema 1.4 (`main.tex:248-260`): if `f'` transforms into `f` via a unimodular
matrix `A` (`x' = α x + β y`, `y' = γ x + δ y` with `det A = ±1`), and `(m, n)` represents `M`
by `f` belonging to root `ϑ`, then `(m', n') = A(m, n)` is coprime, represents `M` by `f'`, and
belongs to `ϑ` if `det A = 1` or `-ϑ` if `det A = -1`. -/
theorem belongsToRoot_of_substForm {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hf' : IsGaussForm f') {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : substForm A f' = f) {m n ϑ M : ℤ} (hbel : BelongsToRoot f m n ϑ M) :
    let m' := A 0 0 * m + A 0 1 * n
    let n' := A 1 0 * m + A 1 1 * n
    (A.det = 1 → BelongsToRoot f' m' n' ϑ M) ∧
    (A.det = -1 → BelongsToRoot f' m' n' (-ϑ) M) := by
  intro m' n'
  rw [belongsToRoot_def] at hbel
  obtain ⟨_, hcop, hM, μ, ν, hbez, hmod⟩ := hbel
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  obtain ⟨b', hb'⟩ := isGaussForm_iff.mp hf'
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have hgb' : gaussB f' = b' := by simp [gaussB_def, hb']
  have hev' : f'.eval m' n' = M := by
    rw [← hM, ← hA, substForm_eval]
  have hdet_eq : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det := (Matrix.det_fin_two A).symm
  have hA_coeff_a : f.a = f'.a * A 0 0 ^ 2 + 2 * b' * A 0 0 * A 1 0 + f'.c * A 1 0 ^ 2 := by
    have := congrArg BinaryQuadraticForm.a hA
    rw [substForm_a, hb'] at this
    linarith
  have hA_coeff_b : b = f'.a * A 0 0 * A 0 1 + b' * (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
      f'.c * A 1 0 * A 1 1 := by
    have := congrArg BinaryQuadraticForm.b hA
    rw [substForm_b, hb, hb'] at this
    linarith
  have hA_coeff_c : f.c = f'.a * A 0 1 ^ 2 + 2 * b' * A 0 1 * A 1 1 + f'.c * A 1 1 ^ 2 := by
    have := congrArg BinaryQuadraticForm.c hA
    rw [substForm_c, hb'] at this
    linarith
  have aux (Δ : ℤ) (hΔ : A.det = Δ) (hΔ2 : Δ ^ 2 = 1) :
      BelongsToRoot f' m' n' (Δ * ϑ) M := by
    let μ' := Δ * (A 1 1 * μ - A 1 0 * ν)
    let ν' := Δ * (-A 0 1 * μ + A 0 0 * ν)
    have hbez' : μ' * m' + ν' * n' = 1 := by
      calc
        μ' * m' + ν' * n' = Δ * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (μ * m + ν * n) := by ring
        _ = Δ * Δ * 1 := by rw [hdet_eq, hΔ, hbez]
        _ = 1 := by linear_combination hΔ2
    have hcop' : IsCoprime m' n' := ⟨μ', ν', hbez'⟩
    have hroot_id : μ' * (b' * m' + f'.c * n') - ν' * (f'.a * m' + b' * n') =
        Δ * (μ * (b * m + f.c * n) - ν * (f.a * m + b * n)) := by
      rw [hA_coeff_a, hA_coeff_b, hA_coeff_c]
      ring
    rw [belongsToRoot_def]
    refine ⟨hf', hcop', hev', μ', ν', hbez', ?_⟩
    rw [hgb', hroot_id]
    rw [hgb] at hmod
    exact hmod.mul_left Δ
  constructor
  · intro h1
    simpa only [one_mul] using aux 1 h1 rfl
  · intro h1
    simpa only [neg_one_mul] using aux (-1) h1 (by norm_num)

/-- Section 1.2 first theorem (`main.tex:265-267`): if `M ≠ 0` is represented by `(a, b, c)` at
coprime `(m, n)` belonging to `N` mod `M`, then `M ∣ N² - D` and `(a, b, c)` is properly
equivalent to `(M, N, (N² - D) / M)`. -/
theorem isProperlyEquiv_reprForm {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {m n N M : ℤ} (hMne : M ≠ 0) (hbel : BelongsToRoot f m n N M) :
    M ∣ N ^ 2 - gaussDet f ∧
      IsProperlyEquiv f (gaussForm M N ((N ^ 2 - gaussDet f) / M)) := by
  rw [belongsToRoot_def] at hbel
  obtain ⟨_, _, hM, μ, ν, hbez, hmod⟩ := hbel
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  let ϑ := μ * (b * m + f.c * n) - ν * (f.a * m + b * n)
  have hmod_ϑ : N ≡ ϑ [ZMOD M] := by simpa [hgb] using hmod
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod_ϑ.symm
  have hN : N = ϑ + M * k := by linarith
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![m, -ν; n, μ]
  have hPdet : P.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination hbez
  let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
  have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
  let Q := P * T
  have hQdet : Q.det = 1 := by rw [Matrix.det_mul, hPdet, hTdet, mul_one]
  have hf1_eq : substForm Q f = gaussForm M N ((N ^ 2 - gaussDet f) / M) := by
    have hQ00 : Q 0 0 = m := by simp [Q, P, T]
    have hQ10 : Q 1 0 = n := by simp [Q, P, T]
    have hQ01 : Q 0 1 = m * k - ν := by simp [Q, P, T]; ring
    have hQ11 : Q 1 1 = n * k + μ := by simp [Q, P, T]
    have hQa : (substForm Q f).a = M := by
      rw [← hM, substForm_a, eval_def, hb, hQ00, hQ10]
    have hQb : gaussB (substForm Q f) = N := by
      have hbQ : (substForm Q f).b = 2 * N := by
        rw [substForm_b, hb, hQ00, hQ10, hQ01, hQ11, hN]
        have hev : f.a * m ^ 2 + 2 * b * m * n + f.c * n ^ 2 = M := by
          rw [← hM, eval_def, hb]
        rw [← hev]
        simp only [ϑ]
        ring
      rw [gaussB_def, hbQ]
      omega
    have hdetQ : gaussDet (substForm Q f) = gaussDet f := by
      rw [gaussDet_substForm Q hf, hQdet, one_pow, mul_one]
    have hcQ : M * (substForm Q f).c = N ^ 2 - gaussDet f := by
      have hd : gaussDet (substForm Q f) = gaussB (substForm Q f) ^ 2 -
          (substForm Q f).a * (substForm Q f).c := gaussDet_def _
      rw [hQa, hQb, hdetQ] at hd
      linarith
    have hc_eq : (substForm Q f).c = (N ^ 2 - gaussDet f) / M := by
      rw [← hcQ, Int.mul_ediv_cancel_left _ hMne]
    rw [← gaussForm_reconstruct (isGaussForm_substForm Q hf), hQa, hQb, hc_eq]
  have hdvd : M ∣ N ^ 2 - gaussDet f := by
    have h1 := quadRes_identity_of_coprime_eval hf hM hbez
    have h2 : M ∣ ϑ ^ 2 - gaussDet f := ⟨f.a * ν ^ 2 - 2 * gaussB f * μ * ν + f.c * μ ^ 2, by
      simpa [ϑ, hgb] using h1.symm⟩
    have h3 : M ∣ N ^ 2 - ϑ ^ 2 := ⟨k * (2 * ϑ + M * k), by rw [hN]; ring⟩
    have hsum : M ∣ (N ^ 2 - ϑ ^ 2) + (ϑ ^ 2 - gaussDet f) := dvd_add h3 h2
    simpa only [sub_add_sub_cancel] using hsum
  refine ⟨hdvd, ?_⟩
  have hQinv_det : Q.adjugate.det = 1 := by
    simp [Matrix.det_adjugate, hQdet]
  rw [isProperlyEquiv_iff]
  refine ⟨isProperlyContainedIn_iff.mpr ⟨Q, by omega, hf1_eq⟩,
    isProperlyContainedIn_iff.mpr ⟨Q.adjugate, by omega, ?_⟩⟩
  rw [← hf1_eq, substForm_mul, Matrix.mul_adjugate, hQdet, one_smul, substForm_one]

/-- Non-degenerate witness for `BelongsToRoot` and `isProperlyEquiv_reprForm`: `(1, 1)`
represents `3` by `(1, 0, 2)` belonging to root `2` mod `3`, giving proper equivalence to
`(3, 2, 2)`. -/
theorem ex_belongsToRoot :
    BelongsToRoot (gaussForm 1 0 2) 1 1 2 3 ∧
      IsProperlyEquiv (gaussForm 1 0 2) (gaussForm 3 2 2) := by
  have hbel : BelongsToRoot (gaussForm 1 0 2) 1 1 2 3 := by
    rw [belongsToRoot_def]
    refine ⟨isGaussForm_gaussForm 1 0 2, ⟨1, 0, by norm_num⟩, by simp, 1, 0, by norm_num, ?_⟩
    simp [Int.ModEq]
  have heqv := (isProperlyEquiv_reprForm (isGaussForm_gaussForm 1 0 2) (by decide) hbel).2
  have hform : gaussForm 3 2 ((2 ^ 2 - gaussDet (gaussForm 1 0 2)) / 3) = gaussForm 3 2 2 := by
    norm_num [gaussDet_gaussForm]
  exact ⟨hbel, hform ▸ heqv⟩

end Papers.arxiv_2103_17036
