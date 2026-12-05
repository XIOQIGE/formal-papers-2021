module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenocchi
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2104_02812.GeneratingSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Apostol–Bernoulli Kernels, GABPDP, and Subsection 2.1 Specializations

Shifted exponential tails, truncated Apostol denominators, sharp regularity domain
`IsRegularOrder` across $m \ge 1$ and $m = 0$, formal Apostol kernel powers `apostolKernelPow`,
generalized Apostol–Bernoulli and Nörlund polynomials (`\eqref{e1.12}`, `\eqref{e1.14}`,
`\eqref{e1.17}`, `\eqref{e1.22}`–`\eqref{e1.23}`), generalized Apostol–Bernoulli poly-Daehee
polynomials `gabpdp` and numbers `gabpdn` (`\eqref{e2.1}`), bivariate polynomiality
`gabpdpMvPoly`, Subsection 2.1 specializations, and canonical bridges to
`PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenocchi`, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_02812

open Finset PowerSeries

/-! ### Truncated Apostol denominators -/

section ApostolDenominators

/-- Truncated Apostol denominator $\lambda \exp(X) - \sum_{l=0}^{m-1} \frac{X^l}{l!}$. -/
noncomputable def apostolDenom (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) (lam : R) :
    PowerSeries R :=
  PowerSeries.C lam * PowerSeries.exp R -
    ∑ l ∈ Finset.range m, algebraMap ℚ R (1 / (l.factorial : ℚ)) • PowerSeries.X ^ l

theorem apostolDenom_def (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) (lam : R) :
    apostolDenom R m lam =
      PowerSeries.C lam * PowerSeries.exp R -
        ∑ l ∈ Finset.range m, algebraMap ℚ R (1 / (l.factorial : ℚ)) • PowerSeries.X ^ l := by
  rfl

/-- At $m = 1$, `apostolDenom R 1 lam` simplifies to $\lambda \exp(X) - 1$. -/
theorem apostolDenom_one_left (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    apostolDenom R 1 lam = PowerSeries.C lam * PowerSeries.exp R - 1 := by
  rw [apostolDenom_def, Finset.range_one, Finset.sum_singleton]; simp

/-- Factorization $\exp(X) - \sum_{l=0}^{m-1} \frac{X^l}{l!} =
\frac{X^m}{m!} \cdot \mathrm{hypergeomExpTail}(m)$. -/
theorem apostolDenom_one (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    apostolDenom R m 1 =
      PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) *
        (PowerSeries.X ^ m * PowerSeries.hypergeomExpTail R m) := by
  have hX := PowerSeries.X_pow_mul_hypergeomExpTail R m
  have hsum :
      (∑ k ∈ Finset.range m,
        PowerSeries.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) * PowerSeries.X ^ k) =
        ∑ l ∈ Finset.range m, algebraMap ℚ R (1 / (l.factorial : ℚ)) • PowerSeries.X ^ l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_div, Algebra.smul_def]; rfl
  rw [hsum, ← one_mul (PowerSeries.exp R), ← map_one (PowerSeries.C (R := R)), ← apostolDenom_def,
    ← Nat.cast_smul_eq_nsmul R] at hX
  calc
    apostolDenom R m 1
        = PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ) * (m.factorial : ℚ))) *
            apostolDenom R m 1 := by
          rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one,
            map_one, one_mul]
    _ = PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) *
          ((m.factorial : R) • apostolDenom R m 1) := by
          rw [map_mul, map_natCast, map_mul, mul_assoc, Algebra.smul_def]; rfl
    _ = PowerSeries.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) *
          (PowerSeries.X ^ m * PowerSeries.hypergeomExpTail R m) := by rw [← hX]

@[simp]
theorem constantCoeff_apostolDenom_of_one_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (lam : R) :
    constantCoeff (apostolDenom R m lam) = lam - 1 := by
  rw [apostolDenom_def, map_sub, map_mul, constantCoeff_C, constantCoeff_exp, mul_one, map_sum,
    Finset.sum_eq_single 0]
  · simp [Algebra.smul_def]
  · intro l _ hl0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
    rw [Algebra.smul_def, pow_succ, map_mul, map_mul, constantCoeff_X, mul_zero, mul_zero]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hm))

@[simp]
theorem constantCoeff_apostolDenom_zero {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    constantCoeff (apostolDenom R 0 lam) = lam := by
  rw [apostolDenom_def, Finset.range_zero, Finset.sum_empty, sub_zero, map_mul, constantCoeff_C,
    constantCoeff_exp, mul_one]

private lemma invOfUnit_apostolDenom_mul {m : ℕ} (hm : 1 ≤ m) {lam : ℂ} (hlam : lam ≠ 1) :
    PowerSeries.invOfUnit (apostolDenom ℂ m lam) (Units.mk0 (lam - 1) (sub_ne_zero.mpr hlam)) *
      apostolDenom ℂ m lam = 1 := by
  refine PowerSeries.invOfUnit_mul _ _ ?_
  rw [constantCoeff_apostolDenom_of_one_le (R := ℂ) hm, Units.val_mk0]

end ApostolDenominators

/-! ### Sharp order regularity and formal Apostol kernel powers -/

section ApostolKernelPowers

/-- Sharp regularity domain under which $\left(\frac{x^m}{\lambda e^x - \sum_{l=0}^{m-1}
\frac{x^l}{l!}}\right)^a$ defines a Maclaurin power series at $x = 0$. -/
def IsRegularOrder (m : ℕ) (a lam : ℂ) : Prop :=
  (1 ≤ m ∧ (lam = 1 ∨ ∃ r : ℕ, a = r)) ∨
    (m = 0 ∧ lam ≠ 0 ∧ (lam ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k))

@[simp]
theorem isRegularOrder_iff (m : ℕ) (a lam : ℂ) :
    IsRegularOrder m a lam ↔
      (1 ≤ m ∧ (lam = 1 ∨ ∃ r : ℕ, a = r)) ∨
        (m = 0 ∧ lam ≠ 0 ∧ (lam ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k)) :=
  Iff.rfl

theorem isRegularOrder_iff_of_one_le {m : ℕ} (hm : 1 ≤ m) (a lam : ℂ) :
    IsRegularOrder m a lam ↔ lam = 1 ∨ ∃ r : ℕ, a = r := by
  rw [isRegularOrder_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨hm, h⟩⟩
  rintro (⟨_, h⟩ | ⟨rfl, _⟩)
  · exact h
  · exact absurd hm (by decide)

theorem isRegularOrder_zero_iff (a lam : ℂ) :
    IsRegularOrder 0 a lam ↔ lam ≠ 0 ∧ (lam ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k) := by
  rw [isRegularOrder_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rintro (⟨hm, _⟩ | ⟨_, h⟩)
  · exact absurd hm (by decide)
  · exact h

/-- Formal power series for $\left(\frac{X^m}{\lambda e^X - \sum_{l=0}^{m-1} \frac{X^l}{l!}}
\right)^a \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def apostolKernelPow (m : ℕ) (a lam : ℂ) : PowerSeries ℂ := by
  classical
  exact if hlam : lam = 1 then
    PowerSeries.C ((m.factorial : ℂ) ^ a) *
      PowerSeries.oneAddPow a (PowerSeries.hypergeomBernoulli ℂ m - 1)
  else if h1 : 1 ≤ m ∧ ∃ r : ℕ, a = r then
    (PowerSeries.X ^ m *
      PowerSeries.invOfUnit (apostolDenom ℂ m lam)
        (Units.mk0 (lam - 1) (sub_ne_zero.mpr hlam))) ^ h1.2.choose
  else if _h0 : m = 0 ∧ lam ≠ 0 ∧ (lam ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k) then
    PowerSeries.C ((lam⁻¹) ^ a) * PowerSeries.rescale (-a) (PowerSeries.exp ℂ)
  else 0

/-- Evaluation of `apostolKernelPow` at $\lambda = 1$. -/
@[simp]
theorem apostolKernelPow_lam_one (m : ℕ) (a : ℂ) :
    apostolKernelPow m a 1 =
      PowerSeries.C ((m.factorial : ℂ) ^ a) *
        PowerSeries.oneAddPow a (PowerSeries.hypergeomBernoulli ℂ m - 1) := by
  simp [apostolKernelPow]

/-- At $m = 0$ and $\lambda = 1$, `apostolKernelPow 0 a 1` equals
`PowerSeries.rescale (-a) (PowerSeries.exp ℂ)`. -/
theorem apostolKernelPow_zero_one (a : ℂ) :
    apostolKernelPow 0 a 1 = PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  have hb0 : PowerSeries.hypergeomBernoulli ℂ 0 =
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
    ext n
    rw [PowerSeries.coeff_hypergeomBernoulli, Bernoulli.bernoulliHypergeom_zero_left,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]
    simp [div_eq_mul_inv]
  have hsNegX : HasSubst (-PowerSeries.X : PowerSeries ℂ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hsAX : HasSubst (a • PowerSeries.X : PowerSeries ℂ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hsub : (PowerSeries.exp ℂ - 1 : PowerSeries ℂ).subst (-PowerSeries.X) =
      PowerSeries.hypergeomBernoulli ℂ 0 - 1 := by
    rw [hb0, ← coe_substAlgHom hsNegX, map_sub, map_one, coe_substAlgHom,
      ← neg_one_smul ℂ (PowerSeries.X : PowerSeries ℂ), ← PowerSeries.rescale_eq_subst]
  rw [apostolKernelPow_lam_one, Nat.factorial_zero, Nat.cast_one, Complex.one_cpow, map_one,
    one_mul, ← hsub,
    ← PowerSeries.oneAddPow_subst a (HasSubst.of_constantCoeff_zero' (by simp)) hsNegX,
    PowerSeries.oneAddPow_exp_sub_one_eq_rescale_exp, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hsAX hsNegX, ← coe_substAlgHom hsNegX, map_smul,
    coe_substAlgHom, subst_X hsNegX, smul_neg, ← neg_smul, ← PowerSeries.rescale_eq_subst]

/-- Evaluation of `apostolKernelPow` at $m = 0$ on the regular domain $\lambda \ne 0$ and
$\lambda \in \mathrm{slitPlane} \vee a \in \mathbb{Z}$. -/
theorem apostolKernelPow_zero_left {a lam : ℂ} (hlam0 : lam ≠ 0)
    (hreg : lam ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k) :
    apostolKernelPow 0 a lam =
      PowerSeries.C ((lam⁻¹) ^ a) * PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  rcases eq_or_ne lam 1 with rfl | hlam
  · rw [inv_one, Complex.one_cpow, map_one, one_mul, apostolKernelPow_zero_one]
  · classical
    dsimp only [apostolKernelPow]
    split_ifs with h_eq h_le h_0
    · exact absurd h_eq hlam
    · exact absurd h_le.1 (by decide)
    · rfl
    · exact absurd ⟨rfl, hlam0, hreg⟩ h_0

/-- Evaluation of `apostolKernelPow` at $\lambda \ne 1$, $m \ge 1$, and order $a = r$. -/
theorem apostolKernelPow_of_ne_one_natCast {m : ℕ} (hm : 1 ≤ m) {lam : ℂ} (hlam : lam ≠ 1)
    (r : ℕ) :
    apostolKernelPow m (r : ℂ) lam =
      (PowerSeries.X ^ m *
        PowerSeries.invOfUnit (apostolDenom ℂ m lam)
          (Units.mk0 (lam - 1) (sub_ne_zero.mpr hlam))) ^ r := by
  classical
  dsimp only [apostolKernelPow]
  split_ifs with h_eq h_le
  · exact absurd h_eq hlam
  · rw [Nat.cast_injective h_le.2.choose_spec.symm]
  · exact absurd ⟨hm, r, rfl⟩ h_le
  · exact absurd ⟨hm, r, rfl⟩ h_le

/-- At order $a = 0$, `apostolKernelPow m 0 lam = 1` whenever $m \ge 1$ or $\lambda \ne 0$. -/
@[simp]
theorem apostolKernelPow_zero {m : ℕ} {lam : ℂ} (hreg : 1 ≤ m ∨ lam ≠ 0) :
    apostolKernelPow m 0 lam = 1 := by
  rcases eq_or_ne lam 1 with rfl | hlam
  · have hs : HasSubst (PowerSeries.hypergeomBernoulli ℂ m - 1) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    rw [apostolKernelPow_lam_one, Complex.cpow_zero, map_one, one_mul,
      PowerSeries.oneAddPow_zero hs]
  · rcases hreg with hm | hlam0
    · simpa using apostolKernelPow_of_ne_one_natCast hm hlam 0
    · rcases eq_or_ne m 0 with rfl | hm0
      · rw [apostolKernelPow_zero_left hlam0 (Or.inr ⟨0, Int.cast_zero.symm⟩),
          Complex.cpow_zero, map_one, one_mul, neg_zero, rescale_zero, RingHom.coe_comp,
          Function.comp_apply, constantCoeff_exp, map_one]
      · simpa using apostolKernelPow_of_ne_one_natCast (Nat.pos_of_ne_zero hm0) hlam 0

/-- For $r \in \mathbb{N}$ and $m \ge 1$,
$\mathrm{apostolKernelPow}(m, r, \lambda) \cdot \mathrm{apostolDenom}(m, \lambda)^r = X^{mr}$. -/
theorem apostolKernelPow_natCast {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (lam : ℂ) :
    apostolKernelPow m (r : ℂ) lam * apostolDenom ℂ m lam ^ r = PowerSeries.X ^ (m * r) := by
  rcases eq_or_ne lam 1 with rfl | hlam
  · have hcc : constantCoeff (PowerSeries.hypergeomBernoulli ℂ m - 1) = 0 := by simp
    have hfac :
        PowerSeries.C (m.factorial : ℂ) *
          PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) = 1 := by
      rw [← map_mul, ← map_natCast (algebraMap ℚ ℂ), ← map_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, map_one]
    have hbase :
        PowerSeries.C (m.factorial : ℂ) * PowerSeries.hypergeomBernoulli ℂ m *
          (PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) *
            PowerSeries.hypergeomExpTail ℂ m) = 1 := by
      calc
        PowerSeries.C (m.factorial : ℂ) * PowerSeries.hypergeomBernoulli ℂ m *
            (PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) *
              PowerSeries.hypergeomExpTail ℂ m)
            = (PowerSeries.C (m.factorial : ℂ) *
                PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ)))) *
                (PowerSeries.hypergeomExpTail ℂ m * PowerSeries.hypergeomBernoulli ℂ m) := by
              ring
        _ = 1 := by rw [hfac, PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli, mul_one]
    rw [apostolKernelPow_lam_one, PowerSeries.oneAddPow_natCast r hcc, add_sub_cancel,
      Complex.cpow_natCast, map_pow, apostolDenom_one, mul_pow, mul_pow, ← pow_mul]
    calc
      PowerSeries.C (m.factorial : ℂ) ^ r * PowerSeries.hypergeomBernoulli ℂ m ^ r *
          (PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) ^ r *
            (PowerSeries.X ^ (m * r) * PowerSeries.hypergeomExpTail ℂ m ^ r))
          = (PowerSeries.C (m.factorial : ℂ) * PowerSeries.hypergeomBernoulli ℂ m *
              (PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) *
                PowerSeries.hypergeomExpTail ℂ m)) ^ r * PowerSeries.X ^ (m * r) := by
            ring
      _ = PowerSeries.X ^ (m * r) := by rw [hbase, one_pow, one_mul]
  · rw [apostolKernelPow_of_ne_one_natCast hm hlam r, mul_pow, mul_assoc, ← mul_pow,
      invOfUnit_apostolDenom_mul hm hlam, one_pow, mul_one, ← pow_mul]

/-- At $m = 0$ and $\lambda \ne 0$, `apostolKernelPow 0 r lam * apostolDenom ℂ 0 lam ^ r = 1`. -/
theorem apostolKernelPow_zero_natCast (r : ℕ) {lam : ℂ} (hlam0 : lam ≠ 0) :
    apostolKernelPow 0 (r : ℂ) lam * apostolDenom ℂ 0 lam ^ r = 1 := by
  have hexp : PowerSeries.rescale (-(r : ℂ)) (PowerSeries.exp ℂ) * PowerSeries.exp ℂ ^ r = 1 := by
    have h := PowerSeries.exp_mul_exp_eq_exp_add (-(r : ℂ)) (r : ℂ)
    rwa [← PowerSeries.exp_pow_eq_rescale_exp, neg_add_cancel, rescale_zero, RingHom.coe_comp,
      Function.comp_apply, constantCoeff_exp, map_one] at h
  rw [apostolKernelPow_zero_left hlam0 (Or.inr ⟨(r : ℤ), (Int.cast_natCast r).symm⟩),
    apostolDenom_def, Finset.range_zero, Finset.sum_empty, sub_zero, Complex.cpow_natCast,
    mul_pow, ← map_pow, inv_pow]
  rw [show PowerSeries.C ((lam ^ r)⁻¹) * PowerSeries.rescale (-(r : ℂ)) (PowerSeries.exp ℂ) *
      (PowerSeries.C (lam ^ r) * PowerSeries.exp ℂ ^ r) =
      PowerSeries.C ((lam ^ r)⁻¹ * lam ^ r) *
        (PowerSeries.rescale (-(r : ℂ)) (PowerSeries.exp ℂ) * PowerSeries.exp ℂ ^ r) by
    rw [map_mul]; ring, inv_mul_cancel₀ (pow_ne_zero r hlam0), map_one, hexp, mul_one]

/-- At $m = 1, \lambda = 1$, `apostolKernelPow 1 a 1` equals
`PowerSeries.oneAddPow a (bernoulliPowerSeries ℂ - 1)`. -/
theorem apostolKernelPow_one_lam_one (a : ℂ) :
    apostolKernelPow 1 a 1 = PowerSeries.oneAddPow a (bernoulliPowerSeries ℂ - 1) := by
  have hb : PowerSeries.hypergeomBernoulli ℂ 1 = bernoulliPowerSeries ℂ := by
    ext n
    rw [PowerSeries.coeff_hypergeomBernoulli, Bernoulli.bernoulliHypergeom_one]
    simp [bernoulliPowerSeries, div_eq_mul_inv]
  rw [apostolKernelPow_lam_one, Nat.factorial_one, Nat.cast_one, Complex.one_cpow, map_one,
    one_mul, hb]

/-- At $m = 1, a = 1$, `apostolKernelPow 1 1 lam = PowerSeries.apostolBernoulliKernel lam`. -/
theorem apostolKernelPow_one_one (lam : ℂ) :
    apostolKernelPow 1 1 lam = PowerSeries.apostolBernoulliKernel lam := by
  apply PowerSeries.eq_apostolBernoulliKernel_of_mul_eq
  have h1 := apostolKernelPow_natCast (m := 1) le_rfl 1 lam
  rwa [Nat.cast_one, mul_one, pow_one, pow_one, apostolDenom_one_left, mul_comm] at h1

/-- Order-addition law for `apostolKernelPow` on `IsRegularOrder`. -/
theorem apostolKernelPow_add {m : ℕ} {a b lam : ℂ}
    (ha : IsRegularOrder m a lam) (hb : IsRegularOrder m b lam) :
    apostolKernelPow m (a + b) lam = apostolKernelPow m a lam * apostolKernelPow m b lam := by
  rcases eq_or_ne lam 1 with rfl | hlam
  · simp only [apostolKernelPow_lam_one]
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hs : HasSubst (PowerSeries.hypergeomBernoulli ℂ m - 1) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    rw [Complex.cpow_add _ _ hfac, map_mul, PowerSeries.oneAddPow_add a b hs]
    ring
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨hlam0, ha0⟩ := (isRegularOrder_zero_iff a lam).mp ha
      obtain ⟨_, hb0⟩ := (isRegularOrder_zero_iff b lam).mp hb
      have hab0 : lam ∈ Complex.slitPlane ∨ ∃ k : ℤ, a + b = k := by
        rcases ha0 with hsp | ⟨k1, rfl⟩
        · exact Or.inl hsp
        · rcases hb0 with hsp | ⟨k2, rfl⟩
          · exact Or.inl hsp
          · exact Or.inr ⟨k1 + k2, by push_cast; rfl⟩
      rw [apostolKernelPow_zero_left hlam0 hab0, apostolKernelPow_zero_left hlam0 ha0,
        apostolKernelPow_zero_left hlam0 hb0, Complex.cpow_add a b (inv_ne_zero hlam0),
        map_mul, neg_add, ← PowerSeries.exp_mul_exp_eq_exp_add]
      ring
    · rcases (isRegularOrder_iff_of_one_le hm a lam).mp ha with rfl | ⟨r1, rfl⟩
      · exact absurd rfl hlam
      · rcases (isRegularOrder_iff_of_one_le hm b lam).mp hb with rfl | ⟨r2, rfl⟩
        · exact absurd rfl hlam
        · rw [← Nat.cast_add, apostolKernelPow_of_ne_one_natCast hm hlam (r1 + r2),
            apostolKernelPow_of_ne_one_natCast hm hlam r1,
            apostolKernelPow_of_ne_one_natCast hm hlam r2, pow_add]

/-- At $m = 1$ and $r \in \mathbb{N}$, `apostolKernelPow 1 r lam = apostolKernelPow 1 1 lam ^ r`.
-/
theorem apostolKernelPow_one_natCast (r : ℕ) (lam : ℂ) :
    apostolKernelPow 1 (r : ℂ) lam = apostolKernelPow 1 1 lam ^ r := by
  induction r with
  | zero => simp [apostolKernelPow_zero (Or.inl le_rfl)]
  | succ r ih =>
    have hr : IsRegularOrder 1 (r : ℂ) lam :=
      (isRegularOrder_iff_of_one_le le_rfl (r : ℂ) lam).mpr (Or.inr ⟨r, rfl⟩)
    have h1 : IsRegularOrder 1 1 lam :=
      (isRegularOrder_iff_of_one_le le_rfl 1 lam).mpr (Or.inr ⟨1, Nat.cast_one.symm⟩)
    rw [Nat.cast_add, Nat.cast_one, apostolKernelPow_add hr h1, ih, pow_succ]

/-- At $m = 1$ and $r \in \mathbb{N}$,
$\mathrm{apostolKernelPow}(1, r, \lambda) \cdot (\lambda \exp(X) - 1)^r = X^r$. -/
theorem apostolKernelPow_one_mul_denom_pow (r : ℕ) (lam : ℂ) :
    apostolKernelPow 1 (r : ℂ) lam * (PowerSeries.C lam * PowerSeries.exp ℂ - 1) ^ r =
      PowerSeries.X ^ r := by
  simpa [apostolDenom_one_left] using apostolKernelPow_natCast (m := 1) le_rfl r lam

/-- Canonical bridge from `apostolKernelPow 1 a 1` to `PowerSeries.norlundBernoulli a`. -/
theorem apostolKernelPow_one_lam_one_eq_norlundBernoulli (a : ℂ) :
    apostolKernelPow 1 a 1 = PowerSeries.norlundBernoulli a := by
  have hB0 : constantCoeff (bernoulliPowerSeries ℂ) = 1 := by
    rw [← PowerSeries.apostolBernoulliKernel_one, ← coeff_zero_eq_constantCoeff_apply,
      PowerSeries.apostolBernoulliKernel_one, bernoulliPowerSeries, coeff_mk]
    simp
  rw [apostolKernelPow_one_lam_one, PowerSeries.norlundBernoulli_def]
  let F : PowerSeries ℂ := bernoulliPowerSeries ℂ - 1
  let G : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ ℂ (1 / ((k + 1).factorial : ℚ))
  have hF0 : constantCoeff F = 0 := by rw [map_sub, hB0, map_one, sub_self]
  have hG0 : constantCoeff G = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hXg : PowerSeries.X * (1 + G) = PowerSeries.exp ℂ - 1 := by
    ext (_ | n)
    · simp
    · rw [coeff_succ_X_mul, map_add, coeff_one, coeff_mk, map_sub, coeff_exp, coeff_one]
      by_cases hn : n = 0 <;> simp [hn]
  have hFG : (1 + F) * (1 + G) = 1 := by
    rw [show (1 : PowerSeries ℂ) + F = bernoulliPowerSeries ℂ from add_sub_cancel _ _]
    refine PowerSeries.mul_X_cancel ?_
    rw [mul_assoc, mul_comm (1 + G) PowerSeries.X, hXg, bernoulliPowerSeries_mul_exp_sub_one,
      one_mul]
  have hdFG : (1 + G) * d⁄dX F + (1 + F) * d⁄dX G = 0 := by
    have hd := congrArg (PowerSeries.derivative (R := ℂ)) hFG
    simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul] at hd
    linear_combination hd
  have hsF : HasSubst F := HasSubst.of_constantCoeff_zero' hF0
  have hsG : HasSubst G := HasSubst.of_constantCoeff_zero' hG0
  let P : PowerSeries ℂ := PowerSeries.oneAddPow a F * PowerSeries.oneAddPow a G
  have hP0 : d⁄dX P = 0 := by
    have hmul : (1 + F) * (1 + G) * d⁄dX P = 0 := by
      dsimp only [P]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination (1 + G) * PowerSeries.oneAddPow a G *
          PowerSeries.derivative_oneAddPow a hsF +
        (1 + F) * PowerSeries.oneAddPow a F * PowerSeries.derivative_oneAddPow a hsG +
        PowerSeries.C a * PowerSeries.oneAddPow a F * PowerSeries.oneAddPow a G * hdFG
    rwa [hFG, one_mul] at hmul
  have hP1 : P = 1 := by
    simpa [P, PowerSeries.constantCoeff_oneAddPow a hF0, PowerSeries.constantCoeff_oneAddPow a hG0]
      using (derivative.ext (by rw [hP0, derivative_C]) (by simp) :
        P = PowerSeries.C (constantCoeff P))
  rw [← mul_one (PowerSeries.oneAddPow a F), ← PowerSeries.oneAddPow_mul_oneAddPow_neg a hsG,
    ← mul_assoc]
  change P * PowerSeries.oneAddPow (-a) G = _
  rw [hP1, one_mul]

/-- Canonical bridge from `apostolKernelPow 1 r lam` to
`PowerSeries.apostolBernoulliKernel lam ^ r`. -/
theorem apostolKernelPow_one_natCast_eq_apostolBernoulliKernel (r : ℕ) (lam : ℂ) :
    apostolKernelPow 1 (r : ℂ) lam = PowerSeries.apostolBernoulliKernel lam ^ r := by
  rw [apostolKernelPow_one_natCast, apostolKernelPow_one_one]

end ApostolKernelPowers

/-! ### Generalized Apostol–Bernoulli and Nörlund polynomials and numbers -/

section GenApostolBernoulli

/-- Formal exponential generating series for the generalized Apostol–Bernoulli polynomials. -/
noncomputable def genApostolBernoulliSeries (m : ℕ) (a : ℂ) (η lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolKernelPow m a lam

theorem genApostolBernoulliSeries_def (m : ℕ) (a : ℂ) (η lam : ℂ) :
    genApostolBernoulliSeries m a η lam =
      PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolKernelPow m a lam := by rfl

/-- Generalized Apostol–Bernoulli polynomial $\mathfrak{B}_{n, a}^{[m-1]}(\eta; \lambda)$
(`\eqref{e1.22}`). -/
noncomputable def genApostolBernoulliPoly (m : ℕ) (a : ℂ) (η lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (genApostolBernoulliSeries m a η lam)

theorem genApostolBernoulliPoly_def (m : ℕ) (a : ℂ) (η lam : ℂ) (n : ℕ) :
    genApostolBernoulliPoly m a η lam n =
      (n.factorial : ℂ) * coeff n (genApostolBernoulliSeries m a η lam) := by rfl

/-- Generalized Apostol–Bernoulli number $\mathfrak{B}_{n, a}^{[m-1]}(\lambda)$
(`\eqref{e1.23}`). -/
noncomputable def genApostolBernoulliNumber (m : ℕ) (a : ℂ) (lam : ℂ) (n : ℕ) : ℂ :=
  genApostolBernoulliPoly m a 0 lam n

theorem genApostolBernoulliNumber_def (m : ℕ) (a : ℂ) (lam : ℂ) (n : ℕ) :
    genApostolBernoulliNumber m a lam n = genApostolBernoulliPoly m a 0 lam n := by rfl

/-- Generalized Bernoulli (Nörlund) polynomial $\mathfrak{B}_n^{(a)}(\gamma)$
(`\eqref{e1.12}`). -/
noncomputable def genBernoulliPoly (a γ : ℂ) (n : ℕ) : ℂ :=
  genApostolBernoulliPoly 1 a γ 1 n

/-- Generalized Bernoulli (Nörlund) number $\mathfrak{B}_n^{(a)}$ (`\eqref{e1.14}`). -/
noncomputable def genBernoulliNumber (a : ℂ) (n : ℕ) : ℂ :=
  genApostolBernoulliNumber 1 a 1 n

/-- At $m = 1, \lambda = 1$, `genApostolBernoulliSeries 1 a η 1` equals
`PowerSeries.norlundBernoulliPoly a η`. -/
theorem genApostolBernoulliSeries_one_lam_one (a η : ℂ) :
    genApostolBernoulliSeries 1 a η 1 = PowerSeries.norlundBernoulliPoly a η := by
  rw [genApostolBernoulliSeries_def, apostolKernelPow_one_lam_one_eq_norlundBernoulli,
    PowerSeries.norlundBernoulliPoly_def, mul_comm]

/-- Bridge from `genBernoulliPoly a γ n` to
`Polynomial.aeval γ (Polynomial.norlundBernoulli a n)`. -/
theorem genBernoulliPoly_eq_aeval_norlundBernoulli (a γ : ℂ) (n : ℕ) :
    genBernoulliPoly a γ n = Polynomial.aeval γ (Polynomial.norlundBernoulli a n) := by
  rw [genBernoulliPoly, genApostolBernoulliPoly_def, genApostolBernoulliSeries_one_lam_one,
    PowerSeries.coeff_norlundBernoulliPoly, Algebra.smul_def, map_inv₀, map_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Bridge from `genBernoulliNumber a n` to `norlundBernoulliNumber a n`. -/
theorem genBernoulliNumber_eq_norlundBernoulliNumber (a : ℂ) (n : ℕ) :
    genBernoulliNumber a n = norlundBernoulliNumber a n := by
  rw [genBernoulliNumber, genApostolBernoulliNumber_def, genApostolBernoulliPoly_def,
    genApostolBernoulliSeries_def, apostolKernelPow_one_lam_one_eq_norlundBernoulli,
    PowerSeries.rescale_zero, RingHom.coe_comp, Function.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, one_mul, norlundBernoulliNumber_def]

/-- At $a = 1$, `genBernoulliPoly 1 γ n` equals `Polynomial.aeval γ (Polynomial.bernoulli n)`. -/
theorem genBernoulliPoly_one (γ : ℂ) (n : ℕ) :
    genBernoulliPoly 1 γ n = Polynomial.aeval γ (Polynomial.bernoulli n) := by
  rw [genBernoulliPoly_eq_aeval_norlundBernoulli, Polynomial.norlundBernoulli_one,
    Polynomial.aeval_map_algebraMap]

/-- At $m = 1, a = r \in \mathbb{N}$, `genApostolBernoulliSeries 1 r η lam` equals
`PowerSeries.higherOrderApostolBernoulliPoly r lam η`. -/
theorem genApostolBernoulliSeries_one_natCast (r : ℕ) (η lam : ℂ) :
    genApostolBernoulliSeries 1 (r : ℂ) η lam =
      PowerSeries.higherOrderApostolBernoulliPoly r lam η := by
  rw [genApostolBernoulliSeries_def, apostolKernelPow_one_natCast_eq_apostolBernoulliKernel,
    PowerSeries.higherOrderApostolBernoulliPoly_def, mul_comm]

/-- At $m = 1, a = r \in \mathbb{N}$, `genApostolBernoulliPoly 1 r η lam n` equals
`Polynomial.aeval η (Polynomial.higherOrderApostolBernoulli r lam n)`. -/
theorem genApostolBernoulliPoly_one_natCast (r : ℕ) (η lam : ℂ) (n : ℕ) :
    genApostolBernoulliPoly 1 (r : ℂ) η lam n =
      Polynomial.aeval η (Polynomial.higherOrderApostolBernoulli r lam n) := by
  rw [genApostolBernoulliPoly_def, genApostolBernoulliSeries_one_natCast,
    PowerSeries.coeff_higherOrderApostolBernoulliPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At $m = 1, a = r \in \mathbb{N}$, `genApostolBernoulliNumber 1 r lam n` equals
`higherOrderApostolBernoulliNumber r lam n`. -/
theorem genApostolBernoulliNumber_one_natCast (r : ℕ) (lam : ℂ) (n : ℕ) :
    genApostolBernoulliNumber 1 (r : ℂ) lam n = higherOrderApostolBernoulliNumber r lam n := by
  rw [genApostolBernoulliNumber_def, genApostolBernoulliPoly_one_natCast,
    Polynomial.aeval_higherOrderApostolBernoulli_zero]

/-- At $m = 1, a = 1$, `genApostolBernoulliPoly 1 1 η lam n` equals
`Polynomial.aeval η (Polynomial.higherOrderApostolBernoulli 1 lam n)`. -/
theorem genApostolBernoulliPoly_one_one (η lam : ℂ) (n : ℕ) :
    genApostolBernoulliPoly 1 1 η lam n =
      Polynomial.aeval η (Polynomial.higherOrderApostolBernoulli 1 lam n) := by
  simpa using genApostolBernoulliPoly_one_natCast 1 η lam n

/-- At $m = 1, \lambda = 1, a = r \in \mathbb{N}$, `genApostolBernoulliPoly 1 r η 1 n` equals
`Polynomial.aeval η (Polynomial.norlundBernoulli (r : ℂ) n)`. -/
theorem genApostolBernoulliPoly_one_natCast_lam_one (r : ℕ) (η : ℂ) (n : ℕ) :
    genApostolBernoulliPoly 1 (r : ℂ) η 1 n =
      Polynomial.aeval η (Polynomial.norlundBernoulli (r : ℂ) n) := by
  rw [genApostolBernoulliPoly_one_natCast, Polynomial.higherOrderApostolBernoulli_one_right]

end GenApostolBernoulli

/-! ### Generalized Apostol–Bernoulli poly-Daehee polynomials and Subsection 2.1 specializations -/

section GABPDPDefinitions

/-- Formal exponential generating series for GABPDP
${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta; \lambda)$. -/
noncomputable def gabpdpSeries (k : ℤ) (m : ℕ) (a : ℂ) (γ η lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
    PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolKernelPow m a lam

theorem gabpdpSeries_def (k : ℤ) (m : ℕ) (a : ℂ) (γ η lam : ℂ) :
    gabpdpSeries k m a γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolKernelPow m a lam := by rfl

/-- Generalized Apostol–Bernoulli poly-Daehee polynomial (GABPDP)
${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta; \lambda)$. -/
noncomputable def gabpdp (k : ℤ) (m : ℕ) (a : ℂ) (γ η lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (gabpdpSeries k m a γ η lam)

theorem gabpdp_def (k : ℤ) (m : ℕ) (a : ℂ) (γ η lam : ℂ) (n : ℕ) :
    gabpdp k m a γ η lam n = (n.factorial : ℂ) * coeff n (gabpdpSeries k m a γ η lam) := by rfl

/-- Generalized Apostol–Bernoulli poly-Daehee number (GABPDN)
${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\lambda) :=
{_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(0, 0; \lambda)$. -/
noncomputable def gabpdn (k : ℤ) (m : ℕ) (a : ℂ) (lam : ℂ) (n : ℕ) : ℂ :=
  gabpdp k m a 0 0 lam n

theorem gabpdn_def (k : ℤ) (m : ℕ) (a : ℂ) (lam : ℂ) (n : ℕ) :
    gabpdn k m a lam n = gabpdp k m a 0 0 lam n := by rfl

@[simp]
theorem coeff_gabpdpSeries (k : ℤ) (m : ℕ) (a : ℂ) (γ η lam : ℂ) (n : ℕ) :
    coeff n (gabpdpSeries k m a γ η lam) = gabpdp k m a γ η lam n / (n.factorial : ℂ) := by
  rw [gabpdp_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Formal exponential generating function identity (`\eqref{e2.1}`) for `gabpdp`. -/
theorem eq_2_1 (k : ℤ) (m : ℕ) (a : ℂ) (γ η lam : ℂ) :
    (PowerSeries.mk fun n ↦ gabpdp k m a γ η lam n / (n.factorial : ℂ)) =
      gabpdpSeries k m a γ η lam := by
  ext n; rw [coeff_mk, coeff_gabpdpSeries]

/-- Explicit bivariate polynomial in $\mathbb{C}[\gamma, \eta]$ representing
$(\gamma, \eta) \mapsto {_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta; \lambda)$.
-/
noncomputable def gabpdpMvPoly (k : ℤ) (m : ℕ) (a lam : ℂ) (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ Finset.range (n + 1),
    ∑ j ∈ Finset.range (n - i + 1),
      MvPolynomial.C
        ((n.choose i : ℂ) * ((n - i).choose j : ℂ) *
          gabpdn k m a lam (n - i - j)) *
        Polynomial.aeval (MvPolynomial.X 0) (descPochhammer ℂ i) *
        MvPolynomial.X 1 ^ j

private lemma eval_aeval_descPochhammer_X0 (γ η : ℂ) (i : ℕ) :
    MvPolynomial.eval ![γ, η] (Polynomial.aeval (MvPolynomial.X 0) (descPochhammer ℂ i)) =
      (descPochhammer ℂ i).eval γ := by
  induction i with
  | zero => simp [descPochhammer_zero]
  | succ i ih =>
    rw [descPochhammer_succ_eval, ← ih, descPochhammer_succ_right, map_mul, map_sub,
      Polynomial.aeval_X, map_natCast, map_mul, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero,
      map_natCast]

/-- Evaluation of `gabpdpMvPoly` at `![γ, η]` recovers `gabpdp k m a γ η lam n`. -/
theorem eval_gabpdpMvPoly (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    MvPolynomial.eval ![γ, η] (gabpdpMvPoly k m a lam n) = gabpdp k m a γ η lam n := by
  have hexp0 : PowerSeries.rescale (0 : ℂ) (PowerSeries.exp ℂ) = 1 := by
    rw [rescale_zero, RingHom.coe_comp, Function.comp_apply, constantCoeff_exp, map_one]
  have hfactor :
      gabpdpSeries k m a γ η lam =
        (PowerSeries.rescale η (PowerSeries.exp ℂ) * gabpdpSeries k m a 0 0 lam) *
          PowerSeries.binomialSeries ℂ γ := by
    rw [gabpdpSeries_def, gabpdpSeries_def, PowerSeries.binomialSeries_zero, hexp0]; ring
  rw [gabpdp_def, hfactor, factorial_mul_coeff_mul, gabpdpMvPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.factorial_mul_coeff_binomialSeries,
    mul_comm (PowerSeries.rescale η (PowerSeries.exp ℂ)), factorial_mul_coeff_mul,
    Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero, eval_aeval_descPochhammer_X0, factorial_mul_coeff_rescale_exp]
  rw [gabpdn_def, gabpdp_def]; ring

/-! ### Subsection 2.1 special cases at $m = 1$ -/

/-- Subsection 2.1(1): at $m = 1$ and $r \in \mathbb{N}$, `gabpdpSeries` specializes to
$(1 + X)^{\gamma} \frac{\log(1 + X)}{\mathrm{Li}_k(1 - e^{-X})} e^{\eta X}
\left(\frac{X}{\lambda e^X - 1}\right)^r$. -/
theorem special_case_1 (k : ℤ) (r : ℕ) (γ η lam : ℂ) :
    gabpdpSeries k 1 (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        PowerSeries.apostolBernoulliKernel lam ^ r := by
  rw [gabpdpSeries_def, apostolKernelPow_one_natCast_eq_apostolBernoulliKernel]

/-- Subsection 2.1(1) at $\lambda = 1$ and arbitrary $a \in \mathbb{C}$. -/
theorem special_case_1_lam_one (k : ℤ) (a γ η : ℂ) :
    gabpdpSeries k 1 a γ η 1 =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * PowerSeries.norlundBernoulli a := by
  rw [gabpdpSeries_def, apostolKernelPow_one_lam_one_eq_norlundBernoulli]

/-- Subsection 2.1(1) at $a = 1$, factoring through
`PowerSeries.higherOrderApostolBernoulliPoly 1 lam η`. -/
theorem special_case_1_order_one (k : ℤ) (γ η lam : ℂ) :
    gabpdpSeries k 1 1 γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.higherOrderApostolBernoulliPoly 1 lam η := by
  rw [gabpdpSeries_def, mul_assoc, ← genApostolBernoulliSeries_def,
    show (1 : ℂ) = ((1 : ℕ) : ℂ) from Nat.cast_one.symm, genApostolBernoulliSeries_one_natCast]

/-- Subsection 2.1(2): at $m = 1, \lambda = 1, a = 1$, `gabpdpSeries` specializes to the
Bernoulli poly-Daehee generating series. -/
theorem special_case_2 (k : ℤ) (γ η : ℂ) :
    gabpdpSeries k 1 1 γ η 1 =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * bernoulliPowerSeries ℂ := by
  rw [gabpdpSeries_def, apostolKernelPow_one_one, PowerSeries.apostolBernoulliKernel_one]

/-- Subsection 2.1(3): at $m = 1, k = 1$ and $r \in \mathbb{N}$, `gabpdpSeries` specializes to the
Apostol–Bernoulli-based Daehee generating series. -/
theorem special_case_3 (r : ℕ) (γ η lam : ℂ) :
    gabpdpSeries 1 1 (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        PowerSeries.apostolBernoulliKernel lam ^ r := by
  rw [gabpdpSeries_def, polyDaeheeKernel_one,
    apostolKernelPow_one_natCast_eq_apostolBernoulliKernel]

/-- Subsection 2.1(3) at $m = 1, k = 1$ and arbitrary complex order $a \in \mathbb{C}$. -/
theorem special_case_3_general (a γ η lam : ℂ) :
    gabpdpSeries 1 1 a γ η lam =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolKernelPow 1 a lam := by
  rw [gabpdpSeries_def, polyDaeheeKernel_one]

/-- Subsection 2.1(3) at $m = 1, k = 1, \lambda = 1$ and arbitrary $a \in \mathbb{C}$. -/
theorem special_case_3_lam_one (a γ η : ℂ) :
    gabpdpSeries 1 1 a γ η 1 =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * PowerSeries.norlundBernoulli a := by
  rw [special_case_3_general, apostolKernelPow_one_lam_one_eq_norlundBernoulli]

/-- Subsection 2.1(4): at $m = 1, \eta = 0, a = 0$, `gabpdp` reduces to `polyDaeheePoly k γ n`. -/
theorem special_case_4 (k : ℤ) (γ lam : ℂ) (n : ℕ) :
    gabpdp k 1 0 γ 0 lam n = polyDaeheePoly k γ n := by
  rw [gabpdp_def, gabpdpSeries_def, rescale_zero, RingHom.coe_comp, Function.comp_apply,
    constantCoeff_exp, map_one, mul_one, apostolKernelPow_zero (Or.inl le_rfl), mul_one,
    polyDaeheePoly_def]

/-- Subsection 2.1(5): at $m = 1, k = 1, \eta = 0, a = 0$, `gabpdp` reduces to `daeheePoly γ n`. -/
theorem special_case_5 (γ lam : ℂ) (n : ℕ) :
    gabpdp 1 1 0 γ 0 lam n = daeheePoly γ n := by
  rw [special_case_4, polyDaeheePoly_one]

end GABPDPDefinitions

end Papers.arxiv_2104_02812
