module

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenocchi
public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateEuler
public import Papers.arxiv_2104_08833.Defs

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Functions, Functional Equations, Classical Limits, and Specializations

Formal power series identities, functional equations, canonical `PaperLib` polynomial bridges,
and continuity / $\lambda \to 0$ classical limits (`eqs. (19), (21), (22)`) for `arXiv:2104.08833`.
-/

public section

namespace Papers.arxiv_2104_08833

open Filter Topology
open scoped PowerSeries

/-! ### 1. Formal power series identities for `fubiniKernelSeries` and `degFubiniSeries` -/

private lemma constantCoeff_one_sub_degExp_one (lam : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) = 0 := by
  simp

private lemma hasSubst_one_sub_degExp_one (lam : ℝ) :
    PowerSeries.HasSubst (1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_one_sub_degExp_one lam)

private lemma binomialSeries_one_eq : PowerSeries.binomialSeries ℝ (1 : ℝ) = 1 + PowerSeries.X := by
  ext n
  rcases n with _ | (_ | n)
  · simp [PowerSeries.binomialSeries_coeff]
  · simp [PowerSeries.binomialSeries_coeff, PowerSeries.coeff_one, PowerSeries.coeff_X]
  · simp only [PowerSeries.binomialSeries_coeff, map_add, PowerSeries.coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_X, zero_add]
    have h := Ring.descPochhammer_eq_factorial_smul_choose (1 : ℝ) (n + 2)
    have hfac : ((n + 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))
    rw [nsmul_eq_mul] at h
    have hmul : ((n + 2).factorial : ℝ) * Ring.choose (1 : ℝ) (n + 2) = 0 := by
      rw [← h, descPochhammer_succ_left, descPochhammer_succ_left, Polynomial.smeval_mul,
        Polynomial.smeval_comp, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X]
      simp
    have hch : Ring.choose (1 : ℝ) (n + 2) = 0 := (mul_eq_zero.mp hmul).resolve_left hfac
    rw [ite_eq_right_iff.mpr (by omega)]
    simpa [smul_eq_mul] using hch

/-- Exponent addition law for `fubiniKernelSeries`. -/
theorem fubiniKernelSeries_add (α β lam : ℝ) :
    fubiniKernelSeries (α + β) lam = fubiniKernelSeries α lam * fubiniKernelSeries β lam := by
  rw [fubiniKernelSeries_def, fubiniKernelSeries_def, fubiniKernelSeries_def,
    show -2 * (α + β) = -2 * α + -2 * β by ring, PowerSeries.binomialSeries_add,
    PowerSeries.subst_mul (hasSubst_one_sub_degExp_one lam)]

/-- Multiplicative inverse law
$(2 - e_\lambda^1(X))^{-2\alpha} (2 - e_\lambda^1(X))^{2\alpha} = 1$. -/
theorem fubiniKernelSeries_mul_neg (α lam : ℝ) :
    fubiniKernelSeries α lam * fubiniKernelSeries (-α) lam = 1 := by
  rw [← fubiniKernelSeries_add, add_neg_cancel, fubiniKernelSeries_zero]

/-- Unit-exponent relation $(2 - e_\lambda^1(X))^{-2\alpha} (2 - e_\lambda^1(X)) =
(2 - e_\lambda^1(X))^{-2(\alpha - 1/2)}$. -/
theorem fubiniKernelSeries_mul_two_sub_degExp (α lam : ℝ) :
    fubiniKernelSeries α lam * (2 - PowerSeries.degExp lam 1) =
      fubiniKernelSeries (α - 1 / 2) lam := by
  have h1 : fubiniKernelSeries (-1 / 2) lam = 2 - PowerSeries.degExp lam 1 := by
    rw [fubiniKernelSeries_def, show -2 * (-1 / 2 : ℝ) = 1 by norm_num, binomialSeries_one_eq,
      PowerSeries.subst_add (hasSubst_one_sub_degExp_one lam), PowerSeries.subst_one,
      PowerSeries.subst_X (hasSubst_one_sub_degExp_one lam)]
    ring
  rw [← h1, ← fubiniKernelSeries_add]
  congr 1; ring

private lemma derivative_degExp (lam y : ℝ) :
    d⁄dX (PowerSeries.degExp lam y) = PowerSeries.C y * PowerSeries.degExp lam (y - lam) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp,
    PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def, eq_ratCast, eq_ratCast]
  push_cast
  have hfac : (((n + 1).factorial : ℝ))⁻¹ * ((n : ℝ) + 1) = ((n.factorial : ℝ))⁻¹ := by
    rw [Nat.factorial_succ]; push_cast
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hprod : degenerateDescFactorial lam y (n + 1) =
      y * degenerateDescFactorial lam (y - lam) n := by
    simp only [degenerateDescFactorial_def]
    rw [Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero, mul_comm y]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hprod]
  linear_combination y * degenerateDescFactorial lam (y - lam) n * hfac

/-- Formal derivative of `fubiniKernelSeries α lam` in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem derivative_fubiniKernelSeries (α lam : ℝ) :
    d⁄dX (fubiniKernelSeries α lam) =
      PowerSeries.C (2 * α) * fubiniKernelSeries (α + 1 / 2) lam *
        PowerSeries.degExp lam (1 - lam) := by
  have hsub := hasSubst_one_sub_degExp_one lam
  have hbinom_subst :
      (2 - PowerSeries.degExp lam 1) *
          (d⁄dX (PowerSeries.binomialSeries ℝ (-2 * α))).subst (1 - PowerSeries.degExp lam 1) =
        PowerSeries.C (-2 * α) * fubiniKernelSeries α lam := by
    have hb := congrArg (PowerSeries.subst (1 - PowerSeries.degExp lam 1))
      (PowerSeries.derivative_binomialSeries (-2 * α))
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub, PowerSeries.subst_one,
      PowerSeries.subst_X hsub, ← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul hsub,
      PowerSeries.smul_eq_C_mul] at hb
    rw [show (1 + (1 - PowerSeries.degExp lam 1) : ℝ⟦X⟧) = 2 - PowerSeries.degExp lam 1 by ring,
      ← fubiniKernelSeries_def] at hb
    exact hb
  have hbinom : (2 - PowerSeries.degExp lam 1) * d⁄dX (fubiniKernelSeries α lam) =
      PowerSeries.C (-2 * α) * fubiniKernelSeries α lam * (-PowerSeries.degExp lam (1 - lam)) := by
    rw [fubiniKernelSeries_def, PowerSeries.derivative_subst hsub, Derivation.map_sub,
      Derivation.map_one_eq_zero, zero_sub, derivative_degExp, map_one, one_mul, ← mul_assoc,
      hbinom_subst, ← fubiniKernelSeries_def]
  have hinv := fubiniKernelSeries_mul_neg (1 / 2) lam
  have hhalf : fubiniKernelSeries (-(1 / 2)) lam = 2 - PowerSeries.degExp lam 1 := by
    have h := fubiniKernelSeries_mul_two_sub_degExp 0 lam
    rw [fubiniKernelSeries_zero, one_mul, zero_sub] at h
    exact h.symm
  rw [hhalf] at hinv
  calc
    d⁄dX (fubiniKernelSeries α lam)
        = (fubiniKernelSeries (1 / 2) lam * (2 - PowerSeries.degExp lam 1)) *
            d⁄dX (fubiniKernelSeries α lam) := by rw [hinv, one_mul]
    _ = fubiniKernelSeries (1 / 2) lam *
          ((2 - PowerSeries.degExp lam 1) * d⁄dX (fubiniKernelSeries α lam)) := by ring
    _ = PowerSeries.C (2 * α) * (fubiniKernelSeries α lam * fubiniKernelSeries (1 / 2) lam) *
          PowerSeries.degExp lam (1 - lam) := by
        rw [hbinom, show (-2 * α : ℝ) = -(2 * α) by ring, map_neg]; ring
    _ = PowerSeries.C (2 * α) * fubiniKernelSeries (α + 1 / 2) lam *
          PowerSeries.degExp lam (1 - lam) := by rw [← fubiniKernelSeries_add]

/-- Difference relation in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem degFubiniSeries_add_one (α x lam : ℝ) :
    degFubiniSeries α (x + 1) lam =
      (2 : ℝ⟦X⟧) * degFubiniSeries α x lam -
        PowerSeries.C (Real.sqrt 2) * degFubiniSeries (α - 1 / 2) x lam := by
  have hpow : (2 : ℝ) ^ α = Real.sqrt 2 * (2 : ℝ) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow 2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hsplit : PowerSeries.degExp lam 1 = 2 - (2 - PowerSeries.degExp lam 1) := by ring
  calc
    degFubiniSeries α (x + 1) lam
        = PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam *
            (PowerSeries.degExp lam x * PowerSeries.degExp lam 1) := by
          rw [degFubiniSeries_def, PowerSeries.degExp_add]
    _ = (2 : ℝ⟦X⟧) * degFubiniSeries α x lam -
          PowerSeries.C ((2 : ℝ) ^ α) *
            (fubiniKernelSeries α lam * (2 - PowerSeries.degExp lam 1)) *
            PowerSeries.degExp lam x := by rw [hsplit, degFubiniSeries_def]; ring
    _ = (2 : ℝ⟦X⟧) * degFubiniSeries α x lam -
          PowerSeries.C (Real.sqrt 2) * degFubiniSeries (α - 1 / 2) x lam := by
        rw [fubiniKernelSeries_mul_two_sub_degExp, hpow, map_mul, degFubiniSeries_def]
        congr 1; rw [degFubiniSeries_def]; ring

/-- Formal derivative identity in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem derivative_degFubiniSeries (α x lam : ℝ) :
    d⁄dX (degFubiniSeries α (x + lam) lam) =
      PowerSeries.C (x + lam) * degFubiniSeries α x lam +
        PowerSeries.C (Real.sqrt 2 * α) * degFubiniSeries (α + 1 / 2) (x + 1) lam := by
  have hpow : (2 : ℝ) ^ α * (2 * α) = Real.sqrt 2 * α * (2 : ℝ) ^ (α + 1 / 2) := by
    have h2 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
    calc
      (2 : ℝ) ^ α * (2 * α) = α * ((2 : ℝ) ^ α * (2 : ℝ) ^ (1 : ℝ)) := by rw [← h2]; ring
      _ = α * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (α + 1 / 2)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
      _ = Real.sqrt 2 * α * (2 : ℝ) ^ (α + 1 / 2) := by rw [← Real.sqrt_eq_rpow 2]; ring
  rw [degFubiniSeries_def, mul_assoc, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
    add_zero, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_fubiniKernelSeries, derivative_degExp lam (x + lam), add_sub_cancel_right]
  have hexp1 : PowerSeries.degExp lam (1 - lam) * PowerSeries.degExp lam (x + lam) =
      PowerSeries.degExp lam (x + 1) := by rw [← PowerSeries.degExp_add]; congr 1; ring
  have h2α : (PowerSeries.C (2 * α) : ℝ⟦X⟧) = PowerSeries.C 2 * PowerSeries.C α := by
    rw [← map_mul]
  calc
    PowerSeries.C ((2 : ℝ) ^ α) *
        (fubiniKernelSeries α lam * (PowerSeries.C (x + lam) * PowerSeries.degExp lam x) +
          PowerSeries.degExp lam (x + lam) *
            (PowerSeries.C (2 * α) * fubiniKernelSeries (α + 1 / 2) lam *
              PowerSeries.degExp lam (1 - lam)))
      = PowerSeries.C (x + lam) *
          (PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam * PowerSeries.degExp lam x) +
        (PowerSeries.C ((2 : ℝ) ^ α) * PowerSeries.C (2 * α)) *
          fubiniKernelSeries (α + 1 / 2) lam *
          (PowerSeries.degExp lam (1 - lam) * PowerSeries.degExp lam (x + lam)) := by
        rw [h2α]; ring
    _ = PowerSeries.C (x + lam) * degFubiniSeries α x lam +
          PowerSeries.C (Real.sqrt 2 * α) * degFubiniSeries (α + 1 / 2) (x + 1) lam := by
        rw [← map_mul, hpow, hexp1, map_mul, degFubiniSeries_def, degFubiniSeries_def]; ring

/-! ### 2. Functional equations for `degApostolEulerSeries` and `degApostolBernoulliSeries` -/

/-- Functional equation $(\gamma e_\lambda^1(X) + 1) \mathcal{E}_\lambda^{(1)}(x; \gamma; X) =
2 e_\lambda^x(X)$ for $\gamma \neq -1$. -/
theorem degApostolEulerSeries_one_mul (x lam : ℝ) {gamma : ℝ} (hgamma : gamma ≠ -1) :
    (PowerSeries.C gamma * PowerSeries.degExp lam 1 + 1) *
      degApostolEulerSeries 1 x lam gamma = 2 * PowerSeries.degExp lam x := by
  have hg1 : gamma + 1 ≠ 0 := fun h ↦ hgamma (eq_neg_of_add_eq_zero_left h)
  let u : ℝ⟦X⟧ := PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hinv : (1 + u) * (PowerSeries.binomialSeries ℝ (-1 : ℝ)).subst u = 1 := by
    have h1u : (PowerSeries.binomialSeries ℝ (1 : ℝ)).subst u = 1 + u := by
      rw [binomialSeries_one_eq, PowerSeries.subst_add hu, PowerSeries.subst_one,
        PowerSeries.subst_X hu]
    rw [← h1u, ← PowerSeries.subst_mul hu, ← PowerSeries.binomialSeries_add, add_neg_cancel,
      PowerSeries.binomialSeries_zero, PowerSeries.subst_one]
  have hfac : PowerSeries.C (gamma + 1) * (1 + u) =
      PowerSeries.C gamma * PowerSeries.degExp lam 1 + 1 := by
    dsimp [u]
    calc
      PowerSeries.C (gamma + 1) *
          (1 + PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1))
        = PowerSeries.C (gamma + 1) +
            (PowerSeries.C (gamma + 1) * PowerSeries.C (gamma / (gamma + 1))) *
              (PowerSeries.degExp lam 1 - 1) := by ring
      _ = PowerSeries.C gamma * PowerSeries.degExp lam 1 + 1 := by
          rw [← map_mul, mul_div_cancel₀ _ hg1, map_add, map_one]; ring
  rw [degApostolEulerSeries_def, ← hfac]
  calc
    (PowerSeries.C (gamma + 1) * (1 + u)) *
        (PowerSeries.C ((2 / (gamma + 1)) ^ (1 : ℝ)) *
          (PowerSeries.binomialSeries ℝ (-1 : ℝ)).subst u * PowerSeries.degExp lam x)
      = PowerSeries.C ((gamma + 1) * (2 / (gamma + 1)) ^ (1 : ℝ)) *
          ((1 + u) * (PowerSeries.binomialSeries ℝ (-1 : ℝ)).subst u) *
          PowerSeries.degExp lam x := by rw [map_mul]; ring
    _ = 2 * PowerSeries.degExp lam x := by
        rw [Real.rpow_one, mul_div_cancel₀ _ hg1, hinv, mul_one, map_ofNat]

/-- Functional equation $(\gamma e_\lambda^1(X) - 1)^m \mathcal{B}_\lambda^{(m)}(x; \gamma; X) =
X^m e_\lambda^x(X)$ for all $\gamma \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem degApostolBernoulliSeries_mul_eq (m : ℕ) (x lam gamma : ℝ) :
    (PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1) ^ m *
      degApostolBernoulliSeries m x lam gamma = PowerSeries.X ^ m * PowerSeries.degExp lam x := by
  by_cases hgamma : gamma = 1
  · subst hgamma
    rw [degApostolBernoulliSeries_one_right, map_one, one_mul, ← PowerSeries.X_mul_degExpShift]
    calc
      (PowerSeries.X * PowerSeries.degExpShift lam) ^ m *
          (PowerSeries.degenerateBernoulliNumberSeries lam ^ m * PowerSeries.degExp lam x)
        = PowerSeries.X ^ m *
            (PowerSeries.degenerateBernoulliNumberSeries lam * PowerSeries.degExpShift lam) ^ m *
            PowerSeries.degExp lam x := by rw [mul_pow]; ring
      _ = PowerSeries.X ^ m * PowerSeries.degExp lam x := by
          rw [PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift, one_pow, mul_one]
  · rw [degApostolBernoulliSeries_of_ne_one m x lam hgamma]
    set a : ℝ⟦X⟧ := PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1
    have ha : IsUnit a := by
      rw [PowerSeries.isUnit_iff_constantCoeff,
        show PowerSeries.constantCoeff a = gamma - 1 by simp [a]]
      exact (sub_ne_zero.mpr hgamma).isUnit
    calc
      a ^ m * (Ring.inverse a ^ m * PowerSeries.X ^ m * PowerSeries.degExp lam x)
        = (a * Ring.inverse a) ^ m * PowerSeries.X ^ m * PowerSeries.degExp lam x := by
          rw [mul_pow]; ring
      _ = PowerSeries.X ^ m * PowerSeries.degExp lam x := by
          rw [Ring.mul_inverse_cancel a ha, one_pow, one_mul]

/-! ### 3. Bridge identity Eq. (22) -/

/-- Bridge identity $a_n^{(\alpha)}(x; \lambda) =
2^{-3\alpha} E_n^{(2\alpha)}(x; \lambda; -1/2)$. -/
theorem degFubiniPoly_eq_degApostolEulerPoly (α x lam : ℝ) (n : ℕ) :
    degFubiniPoly α x lam n =
      (2 : ℝ) ^ (-3 * α) * degApostolEulerPoly (2 * α) x lam (-1 / 2) n := by
  have hinner : PowerSeries.C ((-1 / 2 : ℝ) / (-1 / 2 + 1)) * (PowerSeries.degExp lam 1 - 1) =
      1 - PowerSeries.degExp lam 1 := by
    rw [show (-1 / 2 : ℝ) / (-1 / 2 + 1) = -1 by norm_num, map_neg, map_one]; ring
  have hbase : (2 : ℝ) ^ (-3 * α) * (2 / (-1 / 2 + 1 : ℝ)) ^ (2 * α) = (2 : ℝ) ^ α := by
    rw [show (2 / (-1 / 2 + 1 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hser : PowerSeries.C ((2 : ℝ) ^ (-3 * α)) *
      degApostolEulerSeries (2 * α) x lam (-1 / 2) = degFubiniSeries α x lam := by
    rw [degApostolEulerSeries_def, degFubiniSeries_def, hinner,
      show -(2 * α) = -2 * α by ring, ← fubiniKernelSeries_def]
    calc
      PowerSeries.C ((2 : ℝ) ^ (-3 * α)) *
          (PowerSeries.C ((2 / (-1 / 2 + 1 : ℝ)) ^ (2 * α)) * fubiniKernelSeries α lam *
            PowerSeries.degExp lam x)
        = PowerSeries.C ((2 : ℝ) ^ (-3 * α) * (2 / (-1 / 2 + 1 : ℝ)) ^ (2 * α)) *
            fubiniKernelSeries α lam * PowerSeries.degExp lam x := by rw [map_mul]; ring
      _ = PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam * PowerSeries.degExp lam x := by
          rw [hbase]
  rw [degFubiniPoly_def, degApostolEulerPoly_def, ← hser, PowerSeries.coeff_C_mul]; ring

/-- Inverse bridge identity $E_n^{(2\alpha)}(x; \lambda; -1/2) =
2^{3\alpha} a_n^{(\alpha)}(x; \lambda)$. -/
theorem degApostolEulerPoly_neg_half_eq (α x lam : ℝ) (n : ℕ) :
    degApostolEulerPoly (2 * α) x lam (-1 / 2) n =
      (2 : ℝ) ^ (3 * α) * degFubiniPoly α x lam n := by
  rw [degFubiniPoly_eq_degApostolEulerPoly, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 3 * α + -3 * α = 0 by ring,
    Real.rpow_zero, one_mul]

/-- Classical ($\lambda = 0$) bridge identity $E_n^{(2\alpha)}(x; -1/2) =
2^{3\alpha} a_n^{(\alpha)}(x)$. -/
theorem apostolEulerPoly_neg_half_eq (α x : ℝ) (n : ℕ) :
    apostolEulerPoly (2 * α) x (-1 / 2) n = (2 : ℝ) ^ (3 * α) * fubiniTypePoly α x n := by
  simpa [apostolEulerPoly_def, fubiniTypePoly_def] using degApostolEulerPoly_neg_half_eq α x 0 n

/-! ### 4. Canonical `PaperLib` polynomial bridges -/

/-- Half-integer order specialization $a_n^{(m/2)}(\lambda) = 2^{m/2} F_{n, \lambda}^{(m)}(1)$. -/
theorem degFubiniNum_half_natCast_eq_degenerateFubiniPolyOrder (m : ℕ) (lam : ℝ) (n : ℕ) :
    degFubiniNum ((m : ℝ) / 2) lam n =
      (2 : ℝ) ^ ((m : ℝ) / 2) * degenerateFubiniPolyOrder m lam (1 : ℝ) n := by
  have hpow : (2 - PowerSeries.degExp lam 1) ^ m * fubiniKernelSeries ((m : ℝ) / 2) lam = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 by push_cast; ring, pow_succ]
      calc
        ((2 - PowerSeries.degExp lam 1) ^ m * (2 - PowerSeries.degExp lam 1)) *
            fubiniKernelSeries ((m : ℝ) / 2 + 1 / 2) lam
          = (2 - PowerSeries.degExp lam 1) ^ m *
              (fubiniKernelSeries ((m : ℝ) / 2 + 1 / 2) lam *
                (2 - PowerSeries.degExp lam 1)) := by ring
        _ = (2 - PowerSeries.degExp lam 1) ^ m * fubiniKernelSeries ((m : ℝ) / 2) lam := by
            rw [fubiniKernelSeries_mul_two_sub_degExp, add_sub_cancel_right]
        _ = 1 := ih
  have hu : IsUnit ((2 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) ^ m) := by
    refine IsUnit.pow m ?_
    have hc : PowerSeries.constantCoeff (2 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) = 1 := by
      rw [map_sub, map_ofNat, PowerSeries.constantCoeff_degExp]; norm_num
    rw [PowerSeries.isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  have hord := PowerSeries.one_sub_degExp_pow_mul_degenerateFubiniOrder m lam (1 : ℝ)
  rw [show 1 - PowerSeries.C (1 : ℝ) * (PowerSeries.degExp lam 1 - 1) =
      2 - PowerSeries.degExp lam 1 by rw [map_one]; ring] at hord
  have hker : fubiniKernelSeries ((m : ℝ) / 2) lam =
      PowerSeries.mk fun k ↦
        algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) * degenerateFubiniPolyOrder m lam (1 : ℝ) k :=
    hu.mul_right_inj.mp (hpow.trans hord.symm)
  rw [degFubiniNum_def, degFubiniPoly_def, degFubiniSeries_def, PowerSeries.degExp_zero_right,
    mul_one, hker, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Specialization of `degApostolBernoulliPoly` at $m = 1, \gamma = 1$ to Carlitz's degenerate
Bernoulli polynomials. -/
theorem degApostolBernoulliPoly_one_one_right (x lam : ℝ) (n : ℕ) :
    degApostolBernoulliPoly 1 x lam 1 n = Bernoulli.degenerateBernoulli lam x n := by
  rw [degApostolBernoulliPoly_def, degApostolBernoulliSeries_one_right, pow_one,
    ← PowerSeries.degenerateBernoulliSeries_def, Bernoulli.degenerateBernoulli_def, eq_ratCast]
  push_cast; rfl

/-- Specialization of `degApostolBernoulliPoly` at $m = 1, \lambda = 0, \gamma = 1$ to classical
Bernoulli polynomials. -/
theorem degApostolBernoulliPoly_one_zero_one (x : ℝ) (n : ℕ) :
    degApostolBernoulliPoly 1 x 0 1 n = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [degApostolBernoulliPoly_one_one_right, Bernoulli.degenerateBernoulli_zero_left]

private lemma rescale_one_exp :
    PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) = PowerSeries.exp ℝ := by
  ext k; simp

/-- Specialization of `degApostolBernoulliPoly` at $m = 1, \lambda = 0$ to Apostol--Bernoulli
polynomials `apostolBernoulliFun`. -/
theorem degApostolBernoulliPoly_one_zero_eq_apostolBernoulliFun (x gamma : ℝ) (n : ℕ) :
    degApostolBernoulliPoly 1 x 0 gamma n = apostolBernoulliFun n x gamma := by
  have hmul := degApostolBernoulliSeries_mul_eq 1 x 0 gamma
  simp only [pow_one, PowerSeries.degExp_zero_left, rescale_one_exp] at hmul
  have hser := PowerSeries.eq_apostolBernoulliPoly_of_mul_eq hmul
  rw [degApostolBernoulliPoly_def, hser, PowerSeries.coeff_apostolBernoulliPoly,
    apostolBernoulliFun_def]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Specialization of `degApostolBernoulliPoly` at $\lambda = 0$ to higher-order
Apostol--Bernoulli polynomials `Polynomial.higherOrderApostolBernoulli`. -/
theorem degApostolBernoulliPoly_zero_eq_higherOrderApostolBernoulli (m : ℕ) (x gamma : ℝ) (n : ℕ) :
    degApostolBernoulliPoly m x 0 gamma n =
      Polynomial.eval x (Polynomial.higherOrderApostolBernoulli m gamma n) := by
  have hser : degApostolBernoulliSeries m x 0 gamma =
      PowerSeries.higherOrderApostolBernoulliPoly m gamma x := by
    rw [PowerSeries.higherOrderApostolBernoulliPoly_def]
    by_cases hgamma : gamma = 1
    · subst hgamma
      rw [degApostolBernoulliSeries_one_right, PowerSeries.degExp_zero_left]
      congr 2
      apply PowerSeries.eq_apostolBernoulliKernel_of_mul_eq
      rw [map_one, one_mul, ← rescale_one_exp, ← PowerSeries.degExp_zero_left, mul_comm]
      exact PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one 0
    · rw [degApostolBernoulliSeries_of_ne_one m x 0 hgamma]
      simp only [PowerSeries.degExp_zero_left, rescale_one_exp]
      have hk : PowerSeries.X * Ring.inverse (PowerSeries.C gamma * PowerSeries.exp ℝ - 1) =
          PowerSeries.apostolBernoulliKernel gamma := by
        apply PowerSeries.eq_apostolBernoulliKernel_of_mul_eq
        set a : ℝ⟦X⟧ := PowerSeries.C gamma * PowerSeries.exp ℝ - 1
        have ha : IsUnit a := by
          rw [PowerSeries.isUnit_iff_constantCoeff,
            show PowerSeries.constantCoeff a = gamma - 1 by simp [a]]
          exact (sub_ne_zero.mpr hgamma).isUnit
        calc
          a * (PowerSeries.X * Ring.inverse a) = PowerSeries.X * (a * Ring.inverse a) := by ring
          _ = PowerSeries.X := by rw [Ring.mul_inverse_cancel a ha, mul_one]
      rw [← hk, mul_pow]; ring
  rw [degApostolBernoulliPoly_def, hser, PowerSeries.coeff_higherOrderApostolBernoulliPoly]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hmap : (Polynomial.higherOrderApostolBernoulli m gamma n).map (algebraMap ℝ ℝ) =
      Polynomial.higherOrderApostolBernoulli m gamma n := by ext k; simp
  rw [hmap]
  field_simp [hn]

/-- Specialization of `apostolEulerPoly` at $\alpha = 1$ to Apostol--Euler polynomials
`apostolEulerFun`. -/
theorem apostolEulerPoly_one_eq_apostolEulerFun (x : ℝ) {gamma : ℝ} (hgamma : gamma ≠ -1)
    (n : ℕ) :
    apostolEulerPoly 1 x gamma n = apostolEulerFun n x gamma := by
  have hmul := degApostolEulerSeries_one_mul x 0 hgamma
  simp only [PowerSeries.degExp_zero_left, rescale_one_exp] at hmul
  have hser := PowerSeries.eq_apostolEulerPoly_of_mul_eq hgamma hmul
  rw [apostolEulerPoly_def, degApostolEulerPoly_def, hser, PowerSeries.coeff_apostolEulerPoly,
    apostolEulerFun_def]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Specialization of `apostolEulerPoly` at $\alpha = 1, \gamma = 1$ to classical Euler
polynomials. -/
theorem apostolEulerPoly_one_one_eq_euler (x : ℝ) (n : ℕ) :
    apostolEulerPoly 1 x 1 n = Polynomial.aeval x (Polynomial.euler n) := by
  rw [apostolEulerPoly_one_eq_apostolEulerFun x (by norm_num : (1 : ℝ) ≠ -1) n,
    apostolEulerFun_def, Polynomial.apostolEuler_one, Polynomial.eval_map, Polynomial.aeval_def]

/-- Constant coefficient of `degApostolEulerSeries`. -/
theorem constantCoeff_degApostolEulerSeries (α x lam : ℝ) {gamma : ℝ} (hgamma : gamma ≠ -1) :
    PowerSeries.constantCoeff (degApostolEulerSeries α x lam gamma) = (2 / (gamma + 1)) ^ α := by
  have hg1 : gamma + 1 ≠ 0 := fun h ↦ hgamma (eq_neg_of_add_eq_zero_left h)
  let u : ℝ⟦X⟧ := PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1)
  have hfac : PowerSeries.C (gamma + 1) * (1 + u) =
      PowerSeries.C gamma * PowerSeries.degExp lam 1 + 1 := by
    dsimp [u]
    calc
      PowerSeries.C (gamma + 1) *
          (1 + PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1))
        = PowerSeries.C (gamma + 1) +
            (PowerSeries.C (gamma + 1) * PowerSeries.C (gamma / (gamma + 1))) *
              (PowerSeries.degExp lam 1 - 1) := by ring
      _ = PowerSeries.C gamma * PowerSeries.degExp lam 1 + 1 := by
          rw [← map_mul, mul_div_cancel₀ _ hg1, map_add, map_one]; ring
  have hcu1 : (gamma + 1) * (1 + PowerSeries.constantCoeff u) = (gamma + 1) * 1 := by
    have hc := congrArg PowerSeries.constantCoeff hfac
    simpa [PowerSeries.constantCoeff_degExp] using hc
  have hu : PowerSeries.constantCoeff u = 0 := by
    linear_combination mul_left_cancel₀ hg1 hcu1
  have hsub : PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℝ (-α)).subst u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst_eq_sum_range _ hu 0]
    simp [PowerSeries.binomialSeries_coeff]
  rw [degApostolEulerSeries_def]
  change PowerSeries.constantCoeff
      (PowerSeries.C ((2 / (gamma + 1)) ^ α) * (PowerSeries.binomialSeries ℝ (-α)).subst u *
        PowerSeries.degExp lam x) = (2 / (gamma + 1)) ^ α
  rw [map_mul, map_mul, PowerSeries.constantCoeff_C, hsub, PowerSeries.constantCoeff_degExp,
    mul_one, mul_one]

/-- Specialization of `degApostolEulerPoly` at $\alpha = 1, \gamma = 1$ to Carlitz's degenerate
Euler polynomials `Polynomial.degenerateEuler`. -/
theorem degApostolEulerPoly_one_one_right (x lam : ℝ) (n : ℕ) :
    degApostolEulerPoly 1 x lam 1 n = (Polynomial.degenerateEuler lam n).eval x := by
  have hu : IsUnit (PowerSeries.degExp lam 1 + 1 : ℝ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_degExp, map_one]
    norm_num
  have h1 := degApostolEulerSeries_one_mul x lam (by norm_num : (1 : ℝ) ≠ -1)
  rw [map_one, one_mul] at h1
  have h2 := PowerSeries.degExp_add_one_mul_degenerateEulerPoly lam x
  have hser : degApostolEulerSeries 1 x lam 1 = PowerSeries.degenerateEulerPoly lam x :=
    hu.mul_right_injective (h1.trans h2.symm)
  rw [degApostolEulerPoly_def, hser, PowerSeries.factorial_mul_coeff_degenerateEulerPoly]

/-- Specialization of `apostolEulerPoly` at $\gamma = 1$ to Nörlund higher-order Euler
polynomials `Polynomial.norlundEuler`. -/
theorem apostolEulerPoly_eq_norlundEuler (α x : ℝ) (n : ℕ) :
    apostolEulerPoly α x 1 n = Polynomial.aeval x (Polynomial.norlundEuler α n) := by
  have hbin : (PowerSeries.mk fun k ↦ algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) *
      (descPochhammer ℝ k).eval (-α)) = PowerSeries.binomialSeries ℝ (-α) := by
    rw [← PowerSeries.oneAddPow_X_eq_binomialSeries (-α), PowerSeries.oneAddPow_def,
      PowerSeries.X_subst]
  have hser : degApostolEulerSeries α x 0 1 = PowerSeries.norlundEulerPoly α x := by
    rw [degApostolEulerSeries_def, PowerSeries.norlundEulerPoly_def, PowerSeries.norlundEuler_def,
      PowerSeries.oneAddPow_def, hbin, PowerSeries.degExp_zero_left, rescale_one_exp,
      PowerSeries.degExp_zero_left]
    have h2 : (2 / ((1 : ℝ) + 1)) ^ α = 1 := by norm_num
    have hhalf : ((1 : ℝ) / (1 + 1)) = algebraMap ℚ ℝ (1 / 2 : ℚ) := by norm_num
    rw [h2, map_one, one_mul, hhalf]
  rw [apostolEulerPoly_def, degApostolEulerPoly_def, hser, PowerSeries.coeff_norlundEulerPoly,
    Algebra.smul_def, eq_ratCast]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Specialization of `degApostolBernoulliPoly` at $\lambda = 0, \gamma = 1$ to Nörlund
higher-order Bernoulli polynomials `Polynomial.norlundBernoulli`. -/
theorem degApostolBernoulliPoly_zero_one_eq_norlundBernoulli (m : ℕ) (x : ℝ) (n : ℕ) :
    degApostolBernoulliPoly m x 0 1 n =
      Polynomial.aeval x (Polynomial.norlundBernoulli (m : ℝ) n) := by
  have hk : PowerSeries.degenerateBernoulliNumberSeries (0 : ℝ) = bernoulliPowerSeries ℝ := by
    rw [← PowerSeries.apostolBernoulliKernel_one]
    apply PowerSeries.eq_apostolBernoulliKernel_of_mul_eq
    rw [map_one, one_mul, ← rescale_one_exp, ← PowerSeries.degExp_zero_left, mul_comm]
    exact PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one 0
  have hser : degApostolBernoulliSeries m x 0 1 = PowerSeries.norlundBernoulliPoly (m : ℝ) x := by
    rw [degApostolBernoulliSeries_one_right, hk, PowerSeries.degExp_zero_left,
      PowerSeries.norlundBernoulliPoly_def, PowerSeries.norlundBernoulli_natCast]
  rw [degApostolBernoulliPoly_def, hser, PowerSeries.coeff_norlundBernoulliPoly,
    Algebra.smul_def, eq_ratCast]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Half-integer order specialization $a_n^{(1/2)} = \sqrt{2}\, B_n^{\mathrm{ord}}$. -/
theorem fubiniTypeNum_half_eq_orderedBell (n : ℕ) :
    fubiniTypeNum (1 / 2) n = Real.sqrt 2 * (Nat.orderedBell n : ℝ) := by
  rw [fubiniTypeNum_def, fubiniTypePoly_def, ← degFubiniNum_def]
  have h := degFubiniNum_half_natCast_eq_degenerateFubiniPolyOrder 1 0 n
  rwa [Nat.cast_one, degenerateFubiniPolyOrder_one_order, degenerateFubiniPoly_zero_left,
    fubiniPoly_one_right, ← Real.sqrt_eq_rpow] at h

/-! ### 5. Continuity and classical $\lambda \to 0$ limits -/

private lemma continuous_sum_range {g : ℕ → ℝ → ℝ} (hg : ∀ k, Continuous (g k)) (m : ℕ) :
    Continuous (fun lam : ℝ ↦ ∑ k ∈ Finset.range m, g k lam) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hg m)

private lemma continuous_degExp_coeff (x : ℝ) (k : ℕ) :
    Continuous (fun lam : ℝ ↦ PowerSeries.coeff k (PowerSeries.degExp lam x)) := by
  simp only [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
  refine continuous_const.mul ?_
  induction k with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

private lemma continuous_pow_coeff {f : ℝ → ℝ⟦X⟧}
    (hf : ∀ k, Continuous (fun lam ↦ PowerSeries.coeff k (f lam))) (r m : ℕ) :
    Continuous (fun lam ↦ PowerSeries.coeff m (f lam ^ r)) := by
  induction r generalizing m with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]; exact continuous_const
  | succ r ih =>
    simp_rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact continuous_sum_range (fun j ↦ (ih j).mul (hf (m - j))) (m + 1)

private lemma continuous_subst_binomialSeries (s c : ℝ) (k : ℕ) :
    Continuous (fun lam : ℝ ↦
      PowerSeries.coeff k
        ((PowerSeries.binomialSeries ℝ s).subst
          (PowerSeries.C c * (PowerSeries.degExp lam 1 - 1)))) := by
  have hu0 : ∀ lam : ℝ,
      PowerSeries.constantCoeff
        (PowerSeries.C c * (PowerSeries.degExp lam 1 - 1) : ℝ⟦X⟧) = 0 := fun lam ↦ by simp
  have hu_cont : ∀ m, Continuous (fun lam : ℝ ↦
      PowerSeries.coeff m (PowerSeries.C c * (PowerSeries.degExp lam 1 - 1))) := fun m ↦ by
    simp only [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one]
    exact continuous_const.mul ((continuous_degExp_coeff 1 m).sub continuous_const)
  simp_rw [PowerSeries.coeff_subst_eq_sum_range _ (hu0 _) k, smul_eq_mul]
  exact continuous_sum_range (fun r ↦ continuous_const.mul (continuous_pow_coeff hu_cont r k))
    (k + 1)

private lemma continuous_ring_inverse_coeff {f : ℝ → ℝ⟦X⟧} {c : ℝ} (hc : c ≠ 0)
    (hf0 : ∀ lam, PowerSeries.constantCoeff (f lam) = c)
    (hf : ∀ k, Continuous (fun lam ↦ PowerSeries.coeff k (f lam))) (k : ℕ) :
    Continuous (fun lam ↦ PowerSeries.coeff k (Ring.inverse (f lam))) := by
  have hinv : ∀ lam : ℝ, Ring.inverse (f lam) * f lam = 1 := fun lam ↦ by
    refine Ring.inverse_mul_cancel (f lam) ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, hf0 lam]; exact hc.isUnit
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · have h0 : ∀ lam : ℝ, PowerSeries.coeff 0 (Ring.inverse (f lam)) = c⁻¹ := fun lam ↦ by
        have h := congrArg PowerSeries.constantCoeff (hinv lam)
        rw [map_mul, map_one, hf0 lam] at h
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact eq_inv_of_mul_eq_one_left h
      simp_rw [h0]; exact continuous_const
    · have hk : ∀ lam : ℝ, PowerSeries.coeff (k + 1) (Ring.inverse (f lam)) =
          -(∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff j (Ring.inverse (f lam)) *
              PowerSeries.coeff (k + 1 - j) (f lam)) * c⁻¹ := fun lam ↦ by
        have h := congrArg (PowerSeries.coeff (k + 1)) (hinv lam)
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hf0 lam,
          PowerSeries.coeff_one, ite_eq_right (fun h0 ↦ absurd h0 (Nat.succ_ne_zero k))] at h
        have hmul : PowerSeries.coeff (k + 1) (Ring.inverse (f lam)) * c =
            -(∑ j ∈ Finset.range (k + 1),
              PowerSeries.coeff j (Ring.inverse (f lam)) *
                PowerSeries.coeff (k + 1 - j) (f lam)) := eq_neg_of_add_eq_zero_right h
        rw [← hmul, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      simp_rw [hk]
      refine (Continuous.neg ?_).mul continuous_const
      have hsum_lt : ∀ m : ℕ, (∀ j < m, Continuous fun lam ↦
          PowerSeries.coeff j (Ring.inverse (f lam)) *
            PowerSeries.coeff (k + 1 - j) (f lam)) →
          Continuous fun lam ↦ ∑ j ∈ Finset.range m,
            PowerSeries.coeff j (Ring.inverse (f lam)) *
              PowerSeries.coeff (k + 1 - j) (f lam) := by
        intro m
        induction m with
        | zero => intro _; simp [continuous_const]
        | succ m ihm =>
          intro hgm
          simp_rw [Finset.sum_range_succ]
          exact (ihm fun j hj ↦ hgm j (Nat.lt_succ_of_lt hj)).add (hgm m (Nat.lt_succ_self m))
      exact hsum_lt (k + 1) fun j hj ↦ (ih j hj).mul (hf (k + 1 - j))

/-- For fixed $\alpha, x \in \mathbb{R}$ and $n \in \mathbb{N}$, the map
$\lambda \mapsto a_n^{(\alpha)}(x; \lambda)$ is continuous on $\mathbb{R}$. -/
theorem continuous_degFubiniPoly (α x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degFubiniPoly α x lam n) := by
  have hker : ∀ k, Continuous (fun lam : ℝ ↦ PowerSeries.coeff k (fubiniKernelSeries α lam)) := by
    intro k
    have heq : ∀ lam : ℝ, fubiniKernelSeries α lam =
        (PowerSeries.binomialSeries ℝ (-2 * α)).subst
          (PowerSeries.C (-1 : ℝ) * (PowerSeries.degExp lam 1 - 1)) := fun lam ↦ by
      rw [fubiniKernelSeries_def, map_neg, map_one]; ring_nf
    simp_rw [heq]
    exact continuous_subst_binomialSeries (-2 * α) (-1) k
  simp only [degFubiniPoly_def, degFubiniSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine continuous_const.mul (continuous_sum_range (fun j ↦ ?_) (n + 1))
  exact (continuous_sum_range (fun r ↦ continuous_const.mul (hker (j - r))) (j + 1)).mul
    (continuous_degExp_coeff x (n - j))

/-- Classical limit $\lim_{\lambda \to 0} a_n^{(\alpha)}(x; \lambda) = a_n^{(\alpha)}(x)$. -/
theorem tendsto_degFubiniPoly_zero (α x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degFubiniPoly α x lam n) (𝓝 0) (𝓝 (fubiniTypePoly α x n)) := by
  simpa [fubiniTypePoly_def] using (continuous_degFubiniPoly α x n).tendsto 0

/-- Classical limit $\lim_{\lambda \to 0} a_n^{(\alpha)}(\lambda) = a_n^{(\alpha)}$. -/
theorem tendsto_degFubiniNum_zero (α : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degFubiniNum α lam n) (𝓝 0) (𝓝 (fubiniTypeNum α n)) :=
  tendsto_degFubiniPoly_zero α 0 n

/-- Classical limit $\lim_{\lambda \to 0} E_n^{(\alpha)}(x; \lambda; \gamma) =
E_n^{(\alpha)}(x; \gamma)$. -/
theorem tendsto_degApostolEulerPoly_zero (α x gamma : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degApostolEulerPoly α x lam gamma n) (𝓝 0)
      (𝓝 (apostolEulerPoly α x gamma n)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degApostolEulerPoly α x lam gamma n) := by
    simp only [degApostolEulerPoly_def, degApostolEulerSeries_def, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine continuous_const.mul (continuous_sum_range (fun j ↦ ?_) (n + 1))
    exact (continuous_sum_range
        (fun r ↦ continuous_const.mul
          (continuous_subst_binomialSeries (-α) (gamma / (gamma + 1)) (j - r))) (j + 1)).mul
      (continuous_degExp_coeff x (n - j))
  simpa [apostolEulerPoly_def] using hcont.tendsto 0

/-- Classical Euler limit $\lim_{\lambda \to 0} E_n^{(1)}(x; \lambda; 1) = E_n(x)$. -/
theorem tendsto_degApostolEulerPoly_classical (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degApostolEulerPoly 1 x lam 1 n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
  rw [← apostolEulerPoly_one_one_eq_euler x n]
  exact tendsto_degApostolEulerPoly_zero 1 x 1 n

/-- Classical limit $\lim_{\lambda \to 0} B_n^{(m)}(x; \lambda; \gamma) =
B_n^{(m)}(x; 0; \gamma)$. -/
theorem tendsto_degApostolBernoulliPoly_zero (m : ℕ) (x gamma : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degApostolBernoulliPoly m x lam gamma n) (𝓝 0)
      (𝓝 (degApostolBernoulliPoly m x 0 gamma n)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degApostolBernoulliPoly m x lam gamma n) := by
    by_cases hgamma : gamma = 1
    · subst hgamma
      have hshift : ∀ k, Continuous (fun lam : ℝ ↦
          PowerSeries.coeff k (PowerSeries.degExpShift lam)) := fun k ↦ by
        simp only [PowerSeries.coeff_degExpShift, eq_ratCast]
        refine continuous_const.mul ?_
        induction k + 1 with
        | zero => simp [continuous_const]
        | succ r ih =>
          simp_rw [degenerateDescFactorial_succ]
          exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))
      have hbern : ∀ k, Continuous (fun lam : ℝ ↦
          PowerSeries.coeff k (PowerSeries.degenerateBernoulliNumberSeries lam)) := by
        have heq : ∀ lam : ℝ, PowerSeries.degenerateBernoulliNumberSeries lam =
            Ring.inverse (PowerSeries.degExpShift lam) := fun lam ↦ by
          have hu : IsUnit (PowerSeries.degExpShift lam) := by
            rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_degExpShift]
            exact isUnit_one
          exact hu.mul_left_inj.mp
            ((PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift lam).trans
              (Ring.inverse_mul_cancel _ hu).symm)
        intro k; simp_rw [heq]
        exact continuous_ring_inverse_coeff one_ne_zero PowerSeries.constantCoeff_degExpShift
          hshift k
      simp only [degApostolBernoulliPoly_def, degApostolBernoulliSeries_one_right,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact continuous_const.mul
        (continuous_sum_range
          (fun j ↦ (continuous_pow_coeff hbern m j).mul (continuous_degExp_coeff x (n - j)))
          (n + 1))
    · have hinv : ∀ k, Continuous (fun lam : ℝ ↦
          PowerSeries.coeff k (Ring.inverse (PowerSeries.C gamma * PowerSeries.degExp lam 1 -
            1))) :=
        continuous_ring_inverse_coeff (sub_ne_zero.mpr hgamma) (fun lam ↦ by simp)
          (fun k ↦ by
            simp only [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one]
            exact (continuous_const.mul (continuous_degExp_coeff 1 k)).sub continuous_const)
      simp only [degApostolBernoulliPoly_def, degApostolBernoulliSeries_of_ne_one _ _ _ hgamma,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine continuous_const.mul (continuous_sum_range (fun j ↦ ?_) (n + 1))
      exact (continuous_sum_range
          (fun r ↦ (continuous_pow_coeff hinv m r).mul continuous_const) (j + 1)).mul
        (continuous_degExp_coeff x (n - j))
  exact hcont.tendsto 0

/-- Classical Bernoulli limit $\lim_{\lambda \to 0} B_n^{(1)}(x; \lambda; 1) = B_n(x)$. -/
theorem tendsto_degApostolBernoulliPoly_classical (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degApostolBernoulliPoly 1 x lam 1 n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.bernoulli n))) := by
  rw [← degApostolBernoulliPoly_one_zero_one x n]
  exact tendsto_degApostolBernoulliPoly_zero 1 x 1 n

end Papers.arxiv_2104_08833
