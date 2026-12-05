module
/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.RingTheory.PowerSeries.MacMahonOmega
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# MacMahon Partition Analysis Operators and Simplicial Cone Generating Functions

This module formalizes MacMahon's Omega operators $\Omega_{\ge}$ and $\Omega_{\mu=}$ on
multivariate Laurent polynomials, the ceiling-indicator identity for $\Omega_{\mu=}$, and the
unit-inverse and simplicial-cone coefficient formulas for univariate and multivariate formal power
series used in the algebraic proofs of $q,t$-symmetry in Guoce Xin and Yingrui Zhang,
"The $q,t$-symmetry of the generalized $q,t$-Catalan number $C_{(k_1,k_2,k_3)}(q,t)$ and
$C_{(k,k,k,k)}(q,t)$" (`arXiv:2104.04338v2`). The operators `omegaGe` and `invOneSubCX` reuse the
canonical `AddMonoidAlgebra.omegaGe` and `PowerSeries.geomXSeries` carriers from
`PaperLib.RingTheory.PowerSeries.MacMahonOmega`.

## Main declarations

* `Papers.arxiv_2104_04338.laurentMonomial`, `Papers.arxiv_2104_04338.laurentMonomial1`:
  multivariate and univariate Laurent monomials in `AddMonoidAlgebra R (ι →₀ ℤ)` and
  `AddMonoidAlgebra R (Unit →₀ ℤ)`.
* `Papers.arxiv_2104_04338.omegaGe`, `Papers.arxiv_2104_04338.omegaEq`: MacMahon's $R$-linear
  elimination operators $\Omega_{\ge}$ (reusing `AddMonoidAlgebra.omegaGe`) and $\Omega_{\mu=}$.
* `Papers.arxiv_2104_04338.ceil_mul_sub_bounds`,
  `Papers.arxiv_2104_04338.omegaEq_sum_laurentMonomial1_eq_ite`,
  `Papers.arxiv_2104_04338.mul_mem_Icc_iff_eq_ceil`, `Papers.arxiv_2104_04338.skill_formula`:
  ceiling bounds and the constant-term indicator formula for $\Omega_{\mu=}$.
* `Papers.arxiv_2104_04338.invOneSubCX`,
  `Papers.arxiv_2104_04338.coeff_monomial_mul_prod_invOneSubCX`: unit inverse $(1 - w X)^{-1}$
  in `PowerSeries R` (reusing `PowerSeries.geomXSeries`) and the univariate simplicial-cone
  coefficient theorem.
* `Papers.arxiv_2104_04338.mvInvOneSub`, `Papers.arxiv_2104_04338.coeff_mvInvOneSub`,
  `Papers.arxiv_2104_04338.coeff_monomial_mul_prod_mvInvOneSub`: unit inverse
  $(1 - w x^m)^{-1}$ in `MvPowerSeries σ R` for $m \ne 0$ and the multivariate simplicial-cone
  coefficient theorem.
* `Papers.arxiv_2104_04338.exp3`, `Papers.arxiv_2104_04338.mvMonomial_exp3_eq`: multidegree
  constructor in `Fin 3 →₀ ℕ` for three-variable formal power series.

## Source correspondence

* Section 1 (MacMahon's $\Omega_{\ge}$ and $\Omega_{\mu=}$ operators):
  `Papers.arxiv_2104_04338.omegaGe`, `Papers.arxiv_2104_04338.omegaEq`.
* Section 2.1, ``: `Papers.arxiv_2104_04338.ceil_mul_sub_bounds`,
  `Papers.arxiv_2104_04338.omegaEq_sum_laurentMonomial1_eq_ite`,
  `Papers.arxiv_2104_04338.omegaEq_sum_laurentMonomial1_mul_eq_ite`,
  `Papers.arxiv_2104_04338.mul_mem_Icc_iff_eq_ceil`, `Papers.arxiv_2104_04338.skill_formula`.
* Sections 2.3 and 4.2 (rational formal power series generating functions):
  `Papers.arxiv_2104_04338.invOneSubCX`,
  `Papers.arxiv_2104_04338.coeff_monomial_mul_prod_invOneSubCX`,
  `Papers.arxiv_2104_04338.mvInvOneSub`,
  `Papers.arxiv_2104_04338.coeff_monomial_mul_prod_mvInvOneSub`,
  `Papers.arxiv_2104_04338.exp3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

/-! ### Multivariate Laurent Monomials and MacMahon's Omega Operators -/

section LaurentAndOmega

variable {ι κ R : Type*} [Semiring R]

/-- Multivariate Laurent monomial $r \lambda^e$ in `AddMonoidAlgebra R (ι →₀ ℤ)` with exponent
vector `e : ι →₀ ℤ` and coefficient `r : R`. -/
noncomputable def laurentMonomial (e : ι →₀ ℤ) (r : R) : AddMonoidAlgebra R (ι →₀ ℤ) :=
  AddMonoidAlgebra.single e r

theorem laurentMonomial_def (e : ι →₀ ℤ) (r : R) :
    laurentMonomial e r = AddMonoidAlgebra.single e r :=
  rfl

/-- Univariate Laurent monomial $r \mu^m$ in `AddMonoidAlgebra R (Unit →₀ ℤ)` with integer exponent
`m : ℤ` and coefficient `r : R`. -/
noncomputable def laurentMonomial1 (m : ℤ) (r : R) : AddMonoidAlgebra R (Unit →₀ ℤ) :=
  AddMonoidAlgebra.single (Finsupp.single () m) r

theorem laurentMonomial1_def (m : ℤ) (r : R) :
    laurentMonomial1 m r = AddMonoidAlgebra.single (Finsupp.single () m) r :=
  rfl

theorem laurentMonomial1_eq_laurentMonomial (m : ℤ) (r : R) :
    laurentMonomial1 m r = laurentMonomial (Finsupp.single () m) r :=
  rfl

@[simp, grind =]
theorem laurentMonomial_zero (e : ι →₀ ℤ) : laurentMonomial e (0 : R) = 0 :=
  AddMonoidAlgebra.single_zero e

@[simp, grind =]
theorem laurentMonomial_add (e : ι →₀ ℤ) (r₁ r₂ : R) :
    laurentMonomial e (r₁ + r₂) = laurentMonomial e r₁ + laurentMonomial e r₂ :=
  AddMonoidAlgebra.single_add e r₁ r₂

@[simp, grind =]
theorem laurentMonomial_mul (e₁ e₂ : ι →₀ ℤ) (r₁ r₂ : R) :
    laurentMonomial e₁ r₁ * laurentMonomial e₂ r₂ = laurentMonomial (e₁ + e₂) (r₁ * r₂) :=
  AddMonoidAlgebra.single_mul_single e₁ e₂ r₁ r₂

@[simp, grind =]
theorem laurentMonomial_zero_exp : laurentMonomial (0 : ι →₀ ℤ) (1 : R) = 1 :=
  rfl

@[simp, grind =]
theorem smul_laurentMonomial {S : Type*} [SMulZeroClass S R] (s : S) (e : ι →₀ ℤ) (r : R) :
    s • laurentMonomial e r = laurentMonomial e (s • r) :=
  AddMonoidAlgebra.smul_single s e r

@[simp, grind =]
theorem laurentMonomial_pow (e : ι →₀ ℤ) (r : R) (n : ℕ) :
    laurentMonomial e r ^ n = laurentMonomial (n • e) (r ^ n) :=
  AddMonoidAlgebra.single_pow e r n

@[simp, grind =]
theorem laurentMonomial1_zero (m : ℤ) : laurentMonomial1 m (0 : R) = 0 :=
  AddMonoidAlgebra.single_zero _

@[simp, grind =]
theorem laurentMonomial1_add (m : ℤ) (r₁ r₂ : R) :
    laurentMonomial1 m (r₁ + r₂) = laurentMonomial1 m r₁ + laurentMonomial1 m r₂ :=
  AddMonoidAlgebra.single_add _ r₁ r₂

@[simp, grind =]
theorem laurentMonomial1_mul (m₁ m₂ : ℤ) (r₁ r₂ : R) :
    laurentMonomial1 m₁ r₁ * laurentMonomial1 m₂ r₂ = laurentMonomial1 (m₁ + m₂) (r₁ * r₂) := by
  rw [laurentMonomial1_def, laurentMonomial1_def, laurentMonomial1_def,
    AddMonoidAlgebra.single_mul_single, Finsupp.single_add]

@[simp, grind =]
theorem laurentMonomial1_zero_exp : laurentMonomial1 0 (1 : R) = 1 := by
  rw [laurentMonomial1_def, Finsupp.single_zero]
  rfl

@[simp, grind =]
theorem smul_laurentMonomial1 {S : Type*} [SMulZeroClass S R] (s : S) (m : ℤ) (r : R) :
    s • laurentMonomial1 m r = laurentMonomial1 m (s • r) :=
  AddMonoidAlgebra.smul_single s _ r

@[simp, grind =]
theorem laurentMonomial1_pow (m : ℤ) (r : R) (n : ℕ) :
    laurentMonomial1 m r ^ n = laurentMonomial1 (n * m) (r ^ n) := by
  rw [laurentMonomial1_def, laurentMonomial1_def, AddMonoidAlgebra.single_pow,
    Finsupp.smul_single, nsmul_eq_mul]

/-- MacMahon's $\Omega_{\ge}$ operator on multivariate Laurent polynomials, extracting the sum of
coefficients of all terms whose exponents are coordinatewise nonnegative and setting the eliminated
variables equal to $1$, defined via `AddMonoidAlgebra.omegaGe`. -/
noncomputable abbrev omegaGe {ι : Type*} : AddMonoidAlgebra R (ι →₀ ℤ) →ₗ[R] R :=
  AddMonoidAlgebra.omegaGe R

/-- MacMahon's $\Omega_{\mu=}$ operator on multivariate Laurent polynomials, extracting the
constant term independent of the $\mu$ variables. -/
noncomputable def omegaEq : AddMonoidAlgebra R (κ →₀ ℤ) →ₗ[R] R where
  toFun f := f.coeff 0
  map_add' f g := by simp
  map_smul' r f := by simp

theorem omegaGe_eq_paperLib :
    (omegaGe : AddMonoidAlgebra R (ι →₀ ℤ) →ₗ[R] R) = AddMonoidAlgebra.omegaGe R := rfl

theorem omegaGe_def [∀ e : ι →₀ ℤ, Decidable (∀ i, 0 ≤ e i)]
    (f : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaGe f = f.coeff.sum fun e r ↦ if ∀ i, 0 ≤ e i then r else 0 :=
  AddMonoidAlgebra.omegaGe_def R f

theorem omegaEq_def (f : AddMonoidAlgebra R (κ →₀ ℤ)) : omegaEq f = f.coeff 0 := rfl

@[simp, grind =]
theorem omegaGe_laurentMonomial (e : ι →₀ ℤ) (r : R) :
    omegaGe (laurentMonomial e r) =
      @ite _ (∀ i, 0 ≤ e i) (Classical.propDecidable _) r 0 := by
  let _ : Decidable (∀ i, 0 ≤ e i) := Classical.propDecidable _
  exact AddMonoidAlgebra.omegaGe_single R e r

@[simp, grind =]
theorem omegaGe_laurentMonomial1 (m : ℤ) (r : R) :
    omegaGe (laurentMonomial1 m r) = if 0 ≤ m then r else 0 := by
  rw [laurentMonomial1_eq_laurentMonomial, omegaGe_laurentMonomial]
  have hiff : (∀ i : Unit, 0 ≤ Finsupp.single () m i) ↔ 0 ≤ m := by simp
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.mp hm)]

theorem omegaGe_one : omegaGe (1 : AddMonoidAlgebra R (ι →₀ ℤ)) = 1 :=
  AddMonoidAlgebra.omegaGe_one R

@[simp, grind =]
theorem omegaEq_laurentMonomial (e : κ →₀ ℤ) (r : R) :
    omegaEq (laurentMonomial e r) =
      @ite _ (e = 0) (Classical.propDecidable _) r 0 := by
  rw [omegaEq_def, laurentMonomial_def, AddMonoidAlgebra.coeff_single]
  by_cases he : e = 0
  · subst he; rw [Finsupp.single_eq_same, ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne (Ne.symm he), ite_eq_right he]

@[simp, grind =]
theorem omegaEq_laurentMonomial1 (m : ℤ) (r : R) :
    omegaEq (laurentMonomial1 m r) = if m = 0 then r else 0 := by
  rw [laurentMonomial1_eq_laurentMonomial, omegaEq_laurentMonomial]
  have hiff : Finsupp.single () m = 0 ↔ m = 0 := Finsupp.single_eq_zero
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.mp hm)]

@[simp, grind =]
theorem omegaEq_one : omegaEq (1 : AddMonoidAlgebra R (κ →₀ ℤ)) = 1 := by
  rw [← laurentMonomial_zero_exp, omegaEq_laurentMonomial]
  simp

end LaurentAndOmega

/-! ### Ceiling Indicator Formula for $\Omega_{\mu=}$ -/

section SkillFormula

/-- For integers $A$ and $z$ with $z \ge 2$, the ceiling $p = \lceil A / z \rceil$ satisfies
$0 \le p z - A \le z - 1$. -/
theorem ceil_mul_sub_bounds {A z : ℤ} (hz : 2 ≤ z) :
    0 ≤ ⌈(A : ℚ) / z⌉ * z - A ∧ ⌈(A : ℚ) / z⌉ * z - A ≤ z - 1 := by
  have hz_pos : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hle : (A : ℚ) ≤ ⌈(A : ℚ) / z⌉ * z :=
    (div_le_iff₀ hz_pos).mp (Int.le_ceil ((A : ℚ) / z))
  have hlt : (⌈(A : ℚ) / z⌉ : ℚ) * z - z < A := by
    have h1 : (⌈(A : ℚ) / z⌉ : ℚ) - 1 < (A : ℚ) / z := by
      linarith [Int.ceil_lt_add_one ((A : ℚ) / z)]
    have h2 := (lt_div_iff₀ hz_pos).mp h1
    linarith
  have hle_int : A ≤ ⌈(A : ℚ) / z⌉ * z := by exact_mod_cast hle
  have hlt_int : ⌈(A : ℚ) / z⌉ * z - z < A := by exact_mod_cast hlt
  omega

/-- Distributing a univariate Laurent monomial $\mu^{A - z p}$ across $\sum_{i=0}^{z-1} \mu^i$
yields $\sum_{i=0}^{z-1} \mu^{A - z p + i}$. -/
theorem sum_laurentMonomial1_mul {R : Type*} [Semiring R] (A p z : ℤ) :
    (∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : R)) *
        laurentMonomial1 (A - z * p) (1 : R) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 (A - z * p + i) (1 : R) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laurentMonomial1_mul, mul_one, add_comm i (A - z * p)]

/-- Applying $\Omega_{\mu=}$ to $\sum_{i=0}^{z-1} \mu^{A - z p + i}$ yields the indicator of
$z p \in [A, A + (z - 1)]$. -/
theorem omegaEq_sum_laurentMonomial1_eq_ite {R : Type*} [Semiring R] (A p z : ℤ) :
    omegaEq (∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 (A - z * p + i) (1 : R)) =
      if z * p ∈ Finset.Icc A (A + (z - 1)) then (1 : R) else 0 := by
  rw [map_sum]
  simp only [omegaEq_laurentMonomial1]
  have hrew :
      (∑ x ∈ Finset.Icc (0 : ℤ) (z - 1), if A - z * p + x = 0 then (1 : R) else 0) =
        ∑ x ∈ Finset.Icc (0 : ℤ) (z - 1), if x = z * p - A then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : A - z * p + x = 0 ↔ x = z * p - A := by omega
    by_cases hx : x = z * p - A
    · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hiff.mp hx)]
  rw [hrew, Finset.sum_ite_eq']
  have hmem : z * p - A ∈ Finset.Icc (0 : ℤ) (z - 1) ↔ z * p ∈ Finset.Icc A (A + (z - 1)) := by
    simp only [Finset.mem_Icc]
    omega
  by_cases hm : z * p ∈ Finset.Icc A (A + (z - 1))
  · rw [ite_eq_left hm, ite_eq_left (hmem.mpr hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hmem.mp hm)]

/-- Applying $\Omega_{\mu=}$ to $(\sum_{i=0}^{z-1} \mu^i) \mu^{A - z p}$ yields the indicator of
$z p \in [A, A + (z - 1)]$. -/
theorem omegaEq_sum_laurentMonomial1_mul_eq_ite {R : Type*} [Semiring R] (A p z : ℤ) :
    omegaEq ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : R)) *
        laurentMonomial1 (A - z * p) (1 : R)) =
      if z * p ∈ Finset.Icc A (A + (z - 1)) then (1 : R) else 0 := by
  rw [sum_laurentMonomial1_mul, omegaEq_sum_laurentMonomial1_eq_ite]

/-- For integers $A, p, z$ with $z \ge 2$, the multiple $z p$ lies in $[A, A + (z - 1)]$ if and
only if $p = \lceil A / z \rceil$. -/
theorem mul_mem_Icc_iff_eq_ceil {A p z : ℤ} (hz : 2 ≤ z) :
    z * p ∈ Finset.Icc A (A + (z - 1)) ↔ p = ⌈(A : ℚ) / z⌉ := by
  have hz_pos : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  rw [Finset.mem_Icc, eq_comm, Int.ceil_eq_iff, div_le_iff₀ hz_pos, lt_div_iff₀ hz_pos]
  constructor
  · rintro ⟨hle, hub⟩
    refine ⟨?_, ?_⟩
    · have hlt : (p - 1) * z < A := by
        rw [sub_one_mul, mul_comm p z]
        omega
      exact_mod_cast hlt
    · have hle' : A ≤ p * z := by
        rw [mul_comm p z]
        exact hle
      exact_mod_cast hle'
  · rintro ⟨hlt, hle⟩
    have hlt_int : (p - 1) * z < A := by exact_mod_cast hlt
    have hle_int : A ≤ p * z := by exact_mod_cast hle
    rw [sub_one_mul, mul_comm p z] at hlt_int
    rw [mul_comm p z] at hle_int
    omega

/-- For $z \ge 2$, $\Omega_{\mu=} \sum_{i=0}^{z-1} \mu^{A - z p + i}$ equals $1$ if
$p = \lceil A / z \rceil$ and $0$ otherwise. -/
theorem omegaEq_sum_laurentMonomial1_eq_ite_ceil {R : Type*} [Semiring R] {A p z : ℤ}
    (hz : 2 ≤ z) :
    omegaEq (∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 (A - z * p + i) (1 : R)) =
      if p = ⌈(A : ℚ) / z⌉ then (1 : R) else 0 := by
  rw [omegaEq_sum_laurentMonomial1_eq_ite]
  by_cases hp : p = ⌈(A : ℚ) / z⌉
  · rw [ite_eq_left hp, ite_eq_left ((mul_mem_Icc_iff_eq_ceil hz).mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt (mul_mem_Icc_iff_eq_ceil hz).mp hp)]

/-- For $z \ge 2$, $\Omega_{\mu=} ((\sum_{i=0}^{z-1} \mu^i) \mu^{A - z p})$ equals $1$ if
$p = \lceil A / z \rceil$ and $0$ otherwise. -/
theorem omegaEq_sum_laurentMonomial1_mul_eq_ite_ceil {R : Type*} [Semiring R] {A p z : ℤ}
    (hz : 2 ≤ z) :
    omegaEq ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : R)) *
        laurentMonomial1 (A - z * p) (1 : R)) =
      if p = ⌈(A : ℚ) / z⌉ then (1 : R) else 0 := by
  rw [sum_laurentMonomial1_mul, omegaEq_sum_laurentMonomial1_eq_ite_ceil hz]

/-- Ceiling-indicator identity for $\Omega_{\mu=}$: for integers $A$ and $z$ with $z \ge 2$ and
$p = \lceil A / z \rceil$, one has $0 \le p z - A \le z - 1$ and
$\chi(z p \in \{A, \dots, A + z - 1\}) = \Omega_{\mu=} \sum_{i=0}^{z-1} \mu^{A - z p + i} =
\Omega_{\mu=} ((\sum_{i=0}^{z-1} \mu^i) \mu^{A - z p}) = 1$. -/
theorem skill_formula {R : Type*} [Semiring R] (A z : ℤ) (hz : 2 ≤ z) :
    let p : ℤ := ⌈(A : ℚ) / z⌉
    (0 ≤ p * z - A ∧ p * z - A ≤ z - 1) ∧
      (if z * p ∈ Finset.Icc A (A + (z - 1)) then (1 : R) else 0) =
        omegaEq (∑ i ∈ Finset.Icc (0 : ℤ) (z - 1),
          laurentMonomial1 (A - z * p + i) (1 : R)) ∧
      omegaEq (∑ i ∈ Finset.Icc (0 : ℤ) (z - 1),
          laurentMonomial1 (A - z * p + i) (1 : R)) =
        omegaEq ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : R)) *
          laurentMonomial1 (A - z * p) (1 : R)) ∧
      omegaEq ((∑ i ∈ Finset.Icc (0 : ℤ) (z - 1), laurentMonomial1 i (1 : R)) *
          laurentMonomial1 (A - z * p) (1 : R)) = 1 := by
  intro p
  refine ⟨ceil_mul_sub_bounds hz, ?_, ?_, ?_⟩
  · exact (omegaEq_sum_laurentMonomial1_eq_ite A p z).symm
  · rw [sum_laurentMonomial1_mul]
  · rw [omegaEq_sum_laurentMonomial1_mul_eq_ite_ceil hz, ite_eq_left rfl]

end SkillFormula

/-! ### Univariate Formal Power Series Unit Inverses and Simplicial Cones -/

section UnivariatePowerSeries

/-- Constructive `Fintype` instance on the finite fiber
$\{ n : \mathrm{Fin}\,d \to \mathbb{N} \mid k_0 + \sum_j n_j = k \}$, obtained by bounding each
coordinate $n_j \le k$. -/
scoped instance instFintypeNatSimplicialFiber (d k₀ k : ℕ) :
    Fintype { n : Fin d → ℕ // k₀ + ∑ j, n j = k } :=
  Fintype.ofEquiv { f : Fin d → Fin (k + 1) // k₀ + ∑ j, (f j).val = k }
    { toFun := fun f ↦ ⟨fun j ↦ (f.1 j).val, f.2⟩
      invFun := fun n ↦
        ⟨fun j ↦
          ⟨n.1 j, by
            have hj : n.1 j ≤ ∑ i : Fin d, n.1 i :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            have hsum := n.2
            omega⟩,
          n.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun j ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

variable {R : Type*} [CommRing R]

/-- For any $w \in R$, the linear polynomial $1 - w X$ is a unit in `PowerSeries R`. -/
theorem isUnit_one_sub_C_mul_X (w : R) :
    IsUnit (1 - PowerSeries.C w * PowerSeries.X) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Multiplicative inverse $(1 - w X)^{-1} = \sum_{k \ge 0} w^k X^k$ in `PowerSeries R`, defined
via `PowerSeries.geomXSeries`. -/
noncomputable abbrev invOneSubCX (w : R) : PowerSeries R :=
  PowerSeries.geomXSeries w 1

theorem invOneSubCX_def (w : R) :
    invOneSubCX w = PowerSeries.geomXSeries w 1 :=
  rfl

@[simp, grind =]
theorem mul_invOneSubCX (w : R) :
    (1 - PowerSeries.C w * PowerSeries.X) * invOneSubCX w = 1 := by
  simpa only [pow_one] using PowerSeries.one_sub_C_mul_X_pow_mul_geomXSeries w Nat.one_pos

@[simp, grind =]
theorem invOneSubCX_mul (w : R) :
    invOneSubCX w * (1 - PowerSeries.C w * PowerSeries.X) = 1 := by
  simpa only [pow_one] using PowerSeries.geomXSeries_mul_one_sub_C_mul_X_pow w Nat.one_pos

/-- Explicit formal power series representation $(1 - w X)^{-1} = \sum_{k \ge 0} w^k X^k$. -/
theorem invOneSubCX_eq_mk (w : R) :
    invOneSubCX w = PowerSeries.mk fun k ↦ w ^ k :=
  PowerSeries.geomXSeries_one w

theorem coeff_invOneSubCX (w : R) (k : ℕ) :
    PowerSeries.coeff k (invOneSubCX w) = w ^ k := by
  rw [invOneSubCX_eq_mk, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_invOneSubCX (w : R) :
    PowerSeries.constantCoeff (invOneSubCX w) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invOneSubCX, pow_zero]

@[simp, grind =]
theorem invOneSubCX_zero : invOneSubCX (0 : R) = 1 := by
  ext k
  rw [coeff_invOneSubCX, PowerSeries.coeff_one]
  cases k <;> simp

/-- `invOneSubCX w` is a unit in `PowerSeries R`. -/
theorem isUnit_invOneSubCX (w : R) : IsUnit (invOneSubCX w) :=
  ⟨⟨invOneSubCX w, 1 - PowerSeries.C w * PowerSeries.X, invOneSubCX_mul w, mul_invOneSubCX w⟩, rfl⟩

/-- Clearing a $(1 - w X)^{-1}$ factor in `PowerSeries R`. -/
theorem eq_mul_invOneSubCX_iff {a b : PowerSeries R} (w : R) :
    a = b * invOneSubCX w ↔ a * (1 - PowerSeries.C w * PowerSeries.X) = b := by
  constructor
  · rintro rfl
    rw [mul_assoc, invOneSubCX_mul, mul_one]
  · rintro rfl
    rw [mul_assoc, mul_invOneSubCX, mul_one]

@[simp, grind =]
theorem map_invOneSubCX {S : Type*} [CommRing S] (f : R →+* S) (w : R) :
    PowerSeries.map f (invOneSubCX w) = invOneSubCX (f w) := by
  have hmul :
      (1 - PowerSeries.C (f w) * PowerSeries.X) * PowerSeries.map f (invOneSubCX w) = 1 := by
    have h := congr_arg (PowerSeries.map f) (mul_invOneSubCX w)
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X] at h
    exact h
  exact (left_inv_eq_right_inv (invOneSubCX_mul (f w)) hmul).symm

private theorem coeff_prod_invOneSubCX (d : ℕ) (w : Fin d → R) (k : ℕ) :
    PowerSeries.coeff k (∏ j : Fin d, invOneSubCX (w j)) =
      ∑ n : { n : Fin d → ℕ // 0 + ∑ j, n j = k }, ∏ j : Fin d, (w j) ^ (n.1 j) := by
  induction d generalizing k with
  | zero =>
    rw [Fin.prod_univ_zero, PowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk
      have _ : Subsingleton { n : Fin 0 → ℕ // 0 + ∑ j, n j = 0 } :=
        ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
      rw [ite_eq_left rfl, Fintype.sum_subsingleton _ ⟨Fin.elim0, by simp⟩, Fin.prod_univ_zero]
    · rw [ite_eq_right hk]
      have hemp : IsEmpty { n : Fin 0 → ℕ // 0 + ∑ j, n j = k } :=
        ⟨fun n ↦ hk (by simpa using n.2.symm)⟩
      simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    simp_rw [coeff_invOneSubCX, ih (fun j ↦ w j.succ), Finset.mul_sum]
    rw [← Finset.sum_attach (Finset.antidiagonal k)]
    change (∑ p : { p : ℕ × ℕ // p ∈ Finset.antidiagonal k },
        ∑ n' : { n' : Fin d → ℕ // 0 + ∑ j, n' j = p.1.2 },
          (w 0) ^ p.1.1 * ∏ j : Fin d, (w j.succ) ^ (n'.1 j)) =
      ∑ n : { n : Fin (d + 1) → ℕ // 0 + ∑ j, n j = k }, ∏ j : Fin (d + 1), (w j) ^ (n.1 j)
    rw [← Fintype.sum_sigma
      (f := fun x : Σ p : { p : ℕ × ℕ // p ∈ Finset.antidiagonal k },
        { n' : Fin d → ℕ // 0 + ∑ j, n' j = p.1.2 } ↦
          (w 0) ^ x.1.1.1 * ∏ j : Fin d, (w j.succ) ^ (x.2.1 j))]
    let eqv :
        (Σ p : { p : ℕ × ℕ // p ∈ Finset.antidiagonal k },
          { n' : Fin d → ℕ // 0 + ∑ j, n' j = p.1.2 }) ≃
          { n : Fin (d + 1) → ℕ // 0 + ∑ j, n j = k } :=
      { toFun := fun x ↦
          ⟨Fin.cons x.1.1.1 x.2.1, by
            have hp := Finset.mem_antidiagonal.mp x.1.2
            have hx := x.2.2
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            omega⟩
        invFun := fun n ↦
          ⟨⟨(n.1 0, ∑ j : Fin d, n.1 j.succ), by
              rw [Finset.mem_antidiagonal]
              have hn := n.2
              rw [Fin.sum_univ_succ] at hn
              omega⟩,
            ⟨fun j ↦ n.1 j.succ, by simp⟩⟩
        left_inv := fun x ↦ by
          rcases x with ⟨⟨⟨p₁, p₂⟩, hp⟩, ⟨n', hn'⟩⟩
          have hp' : ∑ j : Fin d, n' j = p₂ := by simpa using hn'
          subst hp'
          ext <;> simp
        right_inv := fun n ↦ by
          ext j
          cases j using Fin.cases <;> simp }
    refine Fintype.sum_equiv eqv _ _ fun x ↦ ?_
    dsimp [eqv]
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- Univariate simplicial-cone product theorem: the $X^k$ coefficient of
$w_0 X^{k_0} \prod_{j=0}^{d-1} (1 - w_j X)^{-1}$ in `PowerSeries R` equals the sum of
$w_0 \prod_{j=0}^{d-1} w_j^{n_j}$ over all $n : \mathrm{Fin}\,d \to \mathbb{N}$ with
$k_0 + \sum_j n_j = k$. -/
theorem coeff_monomial_mul_prod_invOneSubCX (d : ℕ) (k₀ : ℕ) (w₀ : R) (w : Fin d → R) (k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.monomial k₀) w₀ * ∏ j : Fin d, invOneSubCX (w j)) =
      ∑ n : { n : Fin d → ℕ // k₀ + ∑ j, n j = k }, w₀ * ∏ j : Fin d, (w j) ^ (n.1 j) := by
  have hcm :
      PowerSeries.coeff k ((PowerSeries.monomial k₀) w₀ * ∏ j : Fin d, invOneSubCX (w j)) =
        if k₀ ≤ k then w₀ * PowerSeries.coeff (k - k₀) (∏ j : Fin d, invOneSubCX (w j)) else 0 := by
    have h :=
      MvPowerSeries.coeff_monomial_mul (Finsupp.single () k) (Finsupp.single () k₀)
        (∏ j : Fin d, invOneSubCX (w j)) w₀
    have hle : (Finsupp.single () k₀ ≤ Finsupp.single () k) ↔ k₀ ≤ k := by
      simp [Finsupp.le_def]
    have hsub : Finsupp.single () k - Finsupp.single () k₀ = Finsupp.single () (k - k₀) := by
      ext
      simp
    simpa only [PowerSeries.coeff, PowerSeries.monomial, hle, hsub] using h
  rw [hcm]
  by_cases hk : k₀ ≤ k
  · rw [ite_eq_left hk, coeff_prod_invOneSubCX, Finset.mul_sum]
    refine Fintype.sum_equiv
      { toFun := fun n ↦ ⟨n.1, by have hn := n.2; omega⟩
        invFun := fun n ↦ ⟨n.1, by have hn := n.2; omega⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
      _ _ fun _ ↦ rfl
  · rw [ite_eq_right hk]
    have hemp : IsEmpty { n : Fin d → ℕ // k₀ + ∑ j, n j = k } :=
      ⟨fun n ↦ hk (by have hn := n.2; omega)⟩
    simp

end UnivariatePowerSeries

/-! ### Multivariate Formal Power Series Unit Inverses and Simplicial Cones -/

section MultivariatePowerSeries

/-- Constructive `Fintype` on $\{ n : \mathbb{N} \mid n \bullet m = e \}$ when $m \ne 0$, bounded
by $\sum_{s : \sigma} e(s)$. -/
@[instance_reducible]
noncomputable def fintypeNsmulEq {σ : Type*} [Fintype σ] [DecidableEq σ] (m : σ →₀ ℕ)
    (hm : m ≠ 0) (e : σ →₀ ℕ) : Fintype { n : ℕ // n • m = e } :=
  let B : ℕ := ∑ s : σ, e s
  Fintype.ofEquiv { k : Fin (B + 1) // k.val • m = e }
    { toFun := fun k ↦ ⟨k.1.val, k.2⟩
      invFun := fun n ↦
        ⟨⟨n.1, by
            obtain ⟨s₀, hs₀⟩ := DFunLike.ne_iff.mp hm
            have hs₀' : m s₀ ≠ 0 := hs₀
            have he_eq : n.1 * m s₀ = e s₀ := by
              simpa using DFunLike.congr_fun n.2 s₀
            have hle1 : n.1 ≤ e s₀ := by
              rw [← he_eq]
              exact Nat.le_mul_of_pos_right n.1 (Nat.pos_of_ne_zero hs₀')
            have hle2 : e s₀ ≤ B :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)
            omega⟩,
          n.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Constructive `Fintype` instance on $\{ n : \mathbb{N} \mid n \bullet m = e \}$ for
`[NeZero m]`. -/
noncomputable scoped instance instFintypeNsmulEq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m e : σ →₀ ℕ) [NeZero m] : Fintype { n : ℕ // n • m = e } :=
  fintypeNsmulEq m (NeZero.ne m) e

/-- Constructive `Fintype` on the multivariate simplicial-cone fiber
$\{ n : \mathrm{Fin}\,d \to \mathbb{N} \mid m_0 + \sum_j n_j \bullet m_j = e \}$ when every ray
generator $m_j$ is nonzero. -/
@[instance_reducible]
noncomputable def fintypeMvSimplicialFiber {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ)
    (m₀ : σ →₀ ℕ) (m : Fin d → (σ →₀ ℕ)) (hm : ∀ j, m j ≠ 0) (e : σ →₀ ℕ) :
    Fintype { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e } :=
  let B : ℕ := ∑ s : σ, e s
  Fintype.ofEquiv { f : Fin d → Fin (B + 1) // m₀ + ∑ j, (f j).val • m j = e }
    { toFun := fun f ↦ ⟨fun j ↦ (f.1 j).val, f.2⟩
      invFun := fun n ↦
        ⟨fun j ↦
          ⟨n.1 j, by
            obtain ⟨s₀, hs₀⟩ := DFunLike.ne_iff.mp (hm j)
            have hs₀' : m j s₀ ≠ 0 := hs₀
            have he_eq : m₀ s₀ + ∑ i : Fin d, n.1 i * m i s₀ = e s₀ := by
              simpa using DFunLike.congr_fun n.2 s₀
            have hterm : n.1 j * m j s₀ ≤ ∑ i : Fin d, n.1 i * m i s₀ :=
              Finset.single_le_sum (f := fun i : Fin d ↦ n.1 i * m i s₀)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            have hle1 : n.1 j ≤ n.1 j * m j s₀ :=
              Nat.le_mul_of_pos_right (n.1 j) (Nat.pos_of_ne_zero hs₀')
            have hle2 : e s₀ ≤ B :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)
            omega⟩,
          n.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Constructive `Fintype` instance on
$\{ n : \mathrm{Fin}\,d \to \mathbb{N} \mid m_0 + \sum_j n_j \bullet m_j = e \}$ when
`[∀ j, NeZero (m j)]`. -/
noncomputable scoped instance instFintypeMvSimplicialFiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (m₀ : σ →₀ ℕ) (m : Fin d → (σ →₀ ℕ)) [∀ j, NeZero (m j)] (e : σ →₀ ℕ) :
    Fintype { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e } :=
  fintypeMvSimplicialFiber d m₀ m (fun j ↦ NeZero.ne (m j)) e

section MvUnits

variable {σ R : Type*} [CommRing R]

/-- For any nonzero multidegree $m \ne 0$ and coefficient $w \in R$, $1 - w x^m$ is a unit in
`MvPowerSeries σ R`. -/
theorem isUnit_one_sub_mvMonomial {m : σ →₀ ℕ} (hm : m ≠ 0) (w : R) :
    IsUnit (1 - MvPowerSeries.monomial m w) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, MvPowerSeries.constantCoeff_one,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_monomial_ne hm.symm w, sub_zero]
  exact isUnit_one

/-- Multiplicative inverse $(1 - w x^m)^{-1}$ in `MvPowerSeries σ R` for $m \ne 0$. -/
noncomputable def mvInvOneSub (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) : MvPowerSeries σ R :=
  ↑((isUnit_one_sub_mvMonomial hm w).unit⁻¹)

theorem mvInvOneSub_def (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) :
    mvInvOneSub m hm w = ↑((isUnit_one_sub_mvMonomial hm w).unit⁻¹) :=
  rfl

@[simp, grind =]
theorem mul_mvInvOneSub (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) :
    (1 - MvPowerSeries.monomial m w) * mvInvOneSub m hm w = 1 :=
  (isUnit_one_sub_mvMonomial hm w).mul_val_inv

@[simp, grind =]
theorem mvInvOneSub_mul (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) :
    mvInvOneSub m hm w * (1 - MvPowerSeries.monomial m w) = 1 :=
  (isUnit_one_sub_mvMonomial hm w).val_inv_mul

@[simp, grind =]
theorem constantCoeff_mvInvOneSub (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) :
    MvPowerSeries.constantCoeff (mvInvOneSub m hm w) = 1 := by
  have h := congr_arg MvPowerSeries.constantCoeff (mul_mvInvOneSub m hm w)
  rw [map_mul, map_sub, MvPowerSeries.constantCoeff_one,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply (MvPowerSeries.monomial m w),
    MvPowerSeries.coeff_monomial_ne hm.symm w, sub_zero, one_mul] at h
  exact h

@[simp, grind =]
theorem mvInvOneSub_zero (m : σ →₀ ℕ) (hm : m ≠ 0) :
    mvInvOneSub m hm (0 : R) = 1 := by
  have hmul : (1 - MvPowerSeries.monomial m (0 : R)) * 1 = 1 := by simp
  exact left_inv_eq_right_inv (mvInvOneSub_mul m hm 0) hmul

/-- `mvInvOneSub m hm w` is a unit in `MvPowerSeries σ R`. -/
theorem isUnit_mvInvOneSub (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) : IsUnit (mvInvOneSub m hm w) :=
  Units.isUnit _

/-- Clearing a $(1 - w x^m)^{-1}$ factor in `MvPowerSeries σ R`. -/
theorem eq_mul_mvInvOneSub_iff {a b : MvPowerSeries σ R} (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) :
    a = b * mvInvOneSub m hm w ↔ a * (1 - MvPowerSeries.monomial m w) = b := by
  constructor
  · rintro rfl; rw [mul_assoc, mvInvOneSub_mul, mul_one]
  · rintro rfl; rw [mul_assoc, mul_mvInvOneSub, mul_one]

@[simp, grind =]
theorem map_mvInvOneSub {S : Type*} [CommRing S] (f : R →+* S) (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) :
    MvPowerSeries.map f (mvInvOneSub m hm w) = mvInvOneSub m hm (f w) := by
  have hmul :
      (1 - MvPowerSeries.monomial m (f w)) * MvPowerSeries.map f (mvInvOneSub m hm w) = 1 := by
    have h := congr_arg (MvPowerSeries.map f) (mul_mvInvOneSub m hm w)
    rw [map_mul, map_sub, map_one, MvPowerSeries.map_monomial] at h
    exact h
  exact (left_inv_eq_right_inv (mvInvOneSub_mul m hm (f w)) hmul).symm

end MvUnits

section MvSimplicialCone

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Coefficient formula for $(1 - w x^m)^{-1}$ in `MvPowerSeries σ R`: the multidegree-$e$
coefficient equals $\sum_{n \bullet m = e} w^n$. -/
theorem coeff_mvInvOneSub (m : σ →₀ ℕ) (hm : m ≠ 0) (w : R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (mvInvOneSub m hm w) =
      ∑ n ∈ @Finset.univ { n : ℕ // n • m = e } (fintypeNsmulEq m hm e), w ^ n.1 := by
  let ψ : MvPowerSeries σ R := fun d ↦
    ∑ n ∈ @Finset.univ { n : ℕ // n • m = d } (fintypeNsmulEq m hm d), w ^ n.1
  suffices hmul : (1 - MvPowerSeries.monomial m w) * ψ = 1 by
    rw [left_inv_eq_right_inv (mvInvOneSub_mul m hm w) hmul]; rfl
  ext d
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have hm_not_le : ¬ m ≤ 0 := fun hle ↦ hm (le_antisymm hle zero_le)
    rw [ite_eq_right hm_not_le, ite_eq_left rfl, sub_zero]
    let _ : Fintype { n : ℕ // n • m = 0 } := fintypeNsmulEq m hm 0
    have h0_of_eq : ∀ u : { n : ℕ // n • m = 0 }, u.1 = 0 := fun u ↦ by
      by_contra hn0
      obtain ⟨s₀, hs₀⟩ := DFunLike.ne_iff.mp hm
      exact mul_ne_zero hn0 hs₀ (by simpa using DFunLike.congr_fun u.2 s₀)
    have _ : Subsingleton { n : ℕ // n • m = 0 } :=
      ⟨fun a b ↦ Subtype.ext ((h0_of_eq a).trans (h0_of_eq b).symm)⟩
    change (∑ n : { n : ℕ // n • m = 0 }, w ^ n.1) = 1
    rw [Fintype.sum_subsingleton _ ⟨0, zero_nsmul m⟩, pow_zero]
  · rw [ite_eq_right hd0]
    by_cases hle : m ≤ d
    · rw [ite_eq_left hle, sub_eq_zero]
      let _ : Fintype { n : ℕ // n • m = d } := fintypeNsmulEq m hm d
      let _ : Fintype { k : ℕ // k • m = d - m } := fintypeNsmulEq m hm (d - m)
      change (∑ n : { n : ℕ // n • m = d }, w ^ n.1) =
        w * ∑ k : { k : ℕ // k • m = d - m }, w ^ k.1
      rw [Finset.mul_sum]
      have hn_ne_zero : ∀ n : { n : ℕ // n • m = d }, n.1 ≠ 0 :=
        fun n h0 ↦ hd0 (by rw [← n.2, h0, zero_nsmul])
      let eqv : { n : ℕ // n • m = d } ≃ { k : ℕ // k • m = d - m } :=
        { toFun := fun n ↦
            ⟨n.1 - 1, by
              have hsucc : (n.1 - 1) + 1 = n.1 :=
                Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hn_ne_zero n))
              have h1 : (n.1 - 1) • m + m = d := by rw [← succ_nsmul, hsucc, n.2]
              ext s
              have hs := DFunLike.congr_fun h1 s
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Finsupp.coe_smul, Pi.add_apply,
                Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
              omega⟩
          invFun := fun k ↦ ⟨k.1 + 1, by rw [succ_nsmul, k.2, tsub_add_cancel_of_le hle]⟩
          left_inv := fun n ↦
            Subtype.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hn_ne_zero n)))
          right_inv := fun k ↦ Subtype.ext (Nat.add_sub_cancel k.1 1) }
      refine Fintype.sum_equiv eqv _ _ fun n ↦ ?_
      dsimp [eqv]
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hn_ne_zero n))]
      rw [pow_succ']
    · rw [ite_eq_right hle, sub_zero]
      let _ : Fintype { n : ℕ // n • m = d } := fintypeNsmulEq m hm d
      have hemp : IsEmpty { n : ℕ // n • m = d } :=
        ⟨fun n ↦ by
          rcases eq_or_ne n.1 0 with hn0 | hn0
          · exact hd0 (by rw [← n.2, hn0, zero_nsmul])
          · apply hle
            have hsucc : (n.1 - 1) + 1 = n.1 := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)
            rw [← n.2, ← hsucc, succ_nsmul]
            exact le_add_left le_rfl⟩
      change (∑ n : { n : ℕ // n • m = d }, w ^ n.1) = 0
      simp

private theorem coeff_prod_mvInvOneSub (d : ℕ) (m : Fin d → (σ →₀ ℕ))
    (hm : ∀ j, m j ≠ 0) (w : Fin d → R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ j : Fin d, mvInvOneSub (m j) (hm j) (w j)) =
      ∑ n ∈ @Finset.univ { n : Fin d → ℕ // 0 + ∑ j, n j • m j = e }
        (fintypeMvSimplicialFiber d 0 m hm e), ∏ j : Fin d, (w j) ^ (n.1 j) := by
  induction d generalizing e with
  | zero =>
    let _ : Fintype { n : Fin 0 → ℕ // 0 + ∑ j, n j • m j = e } :=
      fintypeMvSimplicialFiber 0 0 m hm e
    rw [Fin.prod_univ_zero, MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he
      have _ : Subsingleton { n : Fin 0 → ℕ // 0 + ∑ j, n j • m j = 0 } :=
        ⟨fun a b ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
      rw [ite_eq_left rfl]
      change 1 = ∑ n : { n : Fin 0 → ℕ // 0 + ∑ j, n j • m j = 0 }, ∏ j : Fin 0, (w j) ^ (n.1 j)
      rw [Fintype.sum_subsingleton _ ⟨Fin.elim0, by simp⟩, Fin.prod_univ_zero]
    · rw [ite_eq_right he]
      have hemp : IsEmpty { n : Fin 0 → ℕ // 0 + ∑ j, n j • m j = e } :=
        ⟨fun n ↦ he (by simpa using n.2.symm)⟩
      change 0 = ∑ n : { n : Fin 0 → ℕ // 0 + ∑ j, n j • m j = e }, ∏ j : Fin 0, (w j) ^ (n.1 j)
      simp
  | succ d ih =>
    let _ : Fintype { n : Fin (d + 1) → ℕ // 0 + ∑ j, n j • m j = e } :=
      fintypeMvSimplicialFiber (d + 1) 0 m hm e
    let ft0 : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), Fintype { n₀ : ℕ // n₀ • m 0 = p.1 } :=
      fun p ↦ fintypeNsmulEq (m 0) (hm 0) p.1
    let ft' : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ),
        Fintype { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = p.2 } :=
      fun p ↦ fintypeMvSimplicialFiber d 0 (fun j ↦ m j.succ) (fun j ↦ hm j.succ) p.2
    rw [Fin.prod_univ_succ, MvPowerSeries.coeff_mul]
    have hstep :
        (∑ p ∈ Finset.antidiagonal e,
            MvPowerSeries.coeff p.1 (mvInvOneSub (m 0) (hm 0) (w 0)) *
              MvPowerSeries.coeff p.2
                (∏ i : Fin d, mvInvOneSub (m i.succ) (hm i.succ) (w i.succ))) =
          ∑ p ∈ Finset.antidiagonal e,
            ∑ n₀ ∈ @Finset.univ { n₀ : ℕ // n₀ • m 0 = p.1 } (ft0 p),
              ∑ n' ∈ @Finset.univ { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = p.2 } (ft' p),
                (w 0) ^ n₀.1 * ∏ j : Fin d, (w j.succ) ^ (n'.1 j) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [coeff_mvInvOneSub, ih (fun j ↦ m j.succ) (fun j ↦ hm j.succ) (fun j ↦ w j.succ) p.2,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hstep, ← Finset.sum_attach (Finset.antidiagonal e)]
    let _ : ∀ p : { p : (σ →₀ ℕ) × (σ →₀ ℕ) // p ∈ Finset.antidiagonal e },
        Fintype { n₀ : ℕ // n₀ • m 0 = p.1.1 } := fun p ↦ ft0 p.1
    let _ : ∀ p : { p : (σ →₀ ℕ) × (σ →₀ ℕ) // p ∈ Finset.antidiagonal e },
        Fintype { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = p.1.2 } := fun p ↦ ft' p.1
    change (∑ p : { p : (σ →₀ ℕ) × (σ →₀ ℕ) // p ∈ Finset.antidiagonal e },
        ∑ n₀ : { n₀ : ℕ // n₀ • m 0 = p.1.1 },
          ∑ n' : { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = p.1.2 },
            (w 0) ^ n₀.1 * ∏ j : Fin d, (w j.succ) ^ (n'.1 j)) =
      ∑ n : { n : Fin (d + 1) → ℕ // 0 + ∑ j, n j • m j = e }, ∏ j : Fin (d + 1), (w j) ^ (n.1 j)
    rw [← Fintype.sum_sigma
      (f := fun q : Σ p : { p : (σ →₀ ℕ) × (σ →₀ ℕ) // p ∈ Finset.antidiagonal e },
        { n₀ : ℕ // n₀ • m 0 = p.1.1 } ↦
          ∑ n' : { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = q.1.1.2 },
            (w 0) ^ q.2.1 * ∏ j : Fin d, (w j.succ) ^ (n'.1 j)),
      ← Fintype.sum_sigma
      (f := fun x : Σ q : (Σ p : { p : (σ →₀ ℕ) × (σ →₀ ℕ) // p ∈ Finset.antidiagonal e },
        { n₀ : ℕ // n₀ • m 0 = p.1.1 }),
          { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = q.1.1.2 } ↦
            (w 0) ^ x.1.2.1 * ∏ j : Fin d, (w j.succ) ^ (x.2.1 j))]
    let eqv :
        (Σ q : (Σ p : { p : (σ →₀ ℕ) × (σ →₀ ℕ) // p ∈ Finset.antidiagonal e },
          { n₀ : ℕ // n₀ • m 0 = p.1.1 }),
            { n' : Fin d → ℕ // 0 + ∑ j, n' j • m j.succ = q.1.1.2 }) ≃
          { n : Fin (d + 1) → ℕ // 0 + ∑ j, n j • m j = e } :=
      { toFun := fun x ↦
          ⟨Fin.cons x.1.2.1 x.2.1, by
            have hp := Finset.mem_antidiagonal.mp x.1.1.2
            have hx0 := x.1.2.2
            have hx' := x.2.2
            rw [zero_add] at hx' ⊢
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            rw [hx0, hx', hp]⟩
        invFun := fun n ↦
          ⟨⟨⟨(n.1 0 • m 0, ∑ j : Fin d, n.1 j.succ • m j.succ), by
                rw [Finset.mem_antidiagonal]
                have hn := n.2
                rw [zero_add, Fin.sum_univ_succ] at hn
                exact hn⟩,
              ⟨n.1 0, rfl⟩⟩,
            ⟨fun j ↦ n.1 j.succ, by rw [zero_add]⟩⟩
        left_inv := fun x ↦ by
          rcases x with ⟨⟨⟨⟨p₁, p₂⟩, hp⟩, ⟨n₀, hn₀⟩⟩, ⟨n', hn'⟩⟩
          change n₀ • m 0 = p₁ at hn₀
          change 0 + ∑ j : Fin d, n' j • m j.succ = p₂ at hn'
          subst hn₀
          rw [zero_add] at hn'
          subst hn'
          ext <;> simp
        right_inv := fun n ↦ by ext j; cases j using Fin.cases <;> simp }
    refine Fintype.sum_equiv eqv _ _ fun x ↦ ?_
    dsimp [eqv]
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- Multivariate simplicial-cone product theorem: for finite index set `σ`, nonzero multidegrees
$m_j \ne 0$, and arbitrary $e : \sigma \to_0 \mathbb{N}$, the $x^e$ coefficient of
$w_0 x^{m_0} \prod_{j=0}^{d-1} (1 - w_j x^{m_j})^{-1}$ equals the sum of
$w_0 \prod_{j=0}^{d-1} w_j^{n_j}$ over all $n : \mathrm{Fin}\,d \to \mathbb{N}$ satisfying
$m_0 + \sum_j n_j \bullet m_j = e$. -/
theorem coeff_monomial_mul_prod_mvInvOneSub (d : ℕ) (m₀ : σ →₀ ℕ)
    (w₀ : R) (m : Fin d → (σ →₀ ℕ)) (hm : ∀ j, m j ≠ 0) (w : Fin d → R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.monomial m₀) w₀ * ∏ j : Fin d, mvInvOneSub (m j) (hm j) (w j)) =
      ∑ n ∈ @Finset.univ { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e }
        (fintypeMvSimplicialFiber d m₀ m hm e), w₀ * ∏ j : Fin d, (w j) ^ (n.1 j) := by
  let _ : Fintype { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e } :=
    fintypeMvSimplicialFiber d m₀ m hm e
  let _ : Fintype { n : Fin d → ℕ // 0 + ∑ j, n j • m j = e - m₀ } :=
    fintypeMvSimplicialFiber d 0 m hm (e - m₀)
  rw [MvPowerSeries.coeff_monomial_mul]
  by_cases hle : m₀ ≤ e
  · rw [ite_eq_left hle, coeff_prod_mvInvOneSub, Finset.mul_sum]
    change (∑ n : { n : Fin d → ℕ // 0 + ∑ j, n j • m j = e - m₀ },
        w₀ * ∏ j : Fin d, (w j) ^ (n.1 j)) =
      ∑ n : { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e }, w₀ * ∏ j : Fin d, (w j) ^ (n.1 j)
    let eqv :
        { n : Fin d → ℕ // 0 + ∑ j, n j • m j = e - m₀ } ≃
          { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e } :=
      { toFun := fun ⟨n, hn⟩ ↦ ⟨n, by rw [zero_add] at hn; rw [hn, add_tsub_cancel_of_le hle]⟩
        invFun := fun ⟨n, hn⟩ ↦ ⟨n, by rw [zero_add, ← hn, add_tsub_cancel_left]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
  · rw [ite_eq_right hle]
    have hemp : IsEmpty { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e } :=
      ⟨fun ⟨n, hn⟩ ↦ hle (by rw [← hn]; exact le_add_right le_rfl)⟩
    change 0 = ∑ n : { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = e }, w₀ * ∏ j : Fin d, (w j) ^ (n.1 j)
    simp

end MvSimplicialCone

end MultivariatePowerSeries

/-! ### Three-Variable Multidegree Constructor `exp3` -/

section Exp3

/-- Multidegree $(k_1, k_2, k_3) \in \mathrm{Fin}\,3 \to_0 \mathbb{N}$ for three-variable formal
power series. -/
noncomputable def exp3 (k₁ k₂ k₃ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k₁, k₂, k₃]

theorem exp3_def (k₁ k₂ k₃ : ℕ) : exp3 k₁ k₂ k₃ = Finsupp.equivFunOnFinite.symm ![k₁, k₂, k₃] :=
  rfl

@[simp, grind =] theorem exp3_apply_zero (k₁ k₂ k₃ : ℕ) : exp3 k₁ k₂ k₃ 0 = k₁ := rfl
@[simp, grind =] theorem exp3_apply_one (k₁ k₂ k₃ : ℕ) : exp3 k₁ k₂ k₃ 1 = k₂ := rfl
@[simp, grind =] theorem exp3_apply_two (k₁ k₂ k₃ : ℕ) : exp3 k₁ k₂ k₃ 2 = k₃ := rfl

@[simp, grind =]
theorem exp3_zero : exp3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem exp3_add (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    exp3 a₁ a₂ a₃ + exp3 b₁ b₂ b₃ = exp3 (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem nsmul_exp3 (n k₁ k₂ k₃ : ℕ) :
    n • exp3 k₁ k₂ k₃ = exp3 (n * k₁) (n * k₂) (n * k₃) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem exp3_eq_iff (a₁ a₂ a₃ b₁ b₂ b₃ : ℕ) :
    exp3 a₁ a₂ a₃ = exp3 b₁ b₂ b₃ ↔ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1
  · simpa using DFunLike.congr_fun h 2
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp, grind =]
theorem exp3_eq_zero_iff (k₁ k₂ k₃ : ℕ) : exp3 k₁ k₂ k₃ = 0 ↔ k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0 := by
  rw [← exp3_zero, exp3_eq_iff]

/-- `exp3 k₁ k₂ k₃` is nonzero if and only if at least one of $k_1, k_2, k_3$ is nonzero. -/
theorem exp3_ne_zero_iff (k₁ k₂ k₃ : ℕ) : exp3 k₁ k₂ k₃ ≠ 0 ↔ k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0 := by
  rw [ne_eq, exp3_eq_zero_iff]; omega

/-- Monomial factorization $w x_0^{k_1} x_1^{k_2} x_2^{k_3}$ in `MvPowerSeries (Fin 3) R`. -/
theorem mvMonomial_exp3_eq {R : Type*} [Semiring R] (k₁ k₂ k₃ : ℕ) (w : R) :
    MvPowerSeries.monomial (exp3 k₁ k₂ k₃) w =
      MvPowerSeries.C w * MvPowerSeries.X 0 ^ k₁ * MvPowerSeries.X 1 ^ k₂ *
        MvPowerSeries.X 2 ^ k₃ := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.X_pow_eq 0 k₁,
    MvPowerSeries.X_pow_eq 1 k₂, MvPowerSeries.X_pow_eq 2 k₃,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.monomial_mul_monomial]
  simp only [zero_add, mul_one]
  have hexp :
      exp3 k₁ k₂ k₃ = Finsupp.single 0 k₁ + Finsupp.single 1 k₂ + Finsupp.single 2 k₃ := by
    ext i; fin_cases i <;> simp
  rw [hexp]

end Exp3

end Papers.arxiv_2104_04338

end
