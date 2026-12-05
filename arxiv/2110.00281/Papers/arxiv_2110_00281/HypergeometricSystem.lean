module

/- Source paper attribution (adapted work):
   Adapted from: Wayne M. Lawton, "An Explanation of Mellin's 1921 Paper",
   arXiv:2110.00281 (v1), https://arxiv.org/abs/2110.00281. Copyright (c) 2021 Wayne M. Lawton,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: formalized in Lean 4; no endorsement by the original author is
   implied.
-/

public import PaperLib.Analysis.MellinTransform.EulerSystem
public import Papers.arxiv_2110_00281.MellinInversion

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Generalized Hypergeometric PDE System for `Z^α`

Lean 4 formalization of Section 3 (Equations (6)–(7), ``, ``, and
Remarks 2–3) of Wayne M. Lawton, *An Explanation of Mellin's 1921 Paper*, `arXiv:2110.00281v1`.

## Main declarations

* `evalNegPartialEuler_mvMellinInv_system`, `evalNegPartialEuler_mvMellinInv_system_div`:
  general `p`-coordinate PDE system (Equations (6)–(7)) for Mellin–Barnes integrals
  `mvMellinInv a F` on `posOrthant p`.
* `exists_finite_multiEulerIter_symbol_iff_exists_mvPolynomial`: finite-order PDE
  characterization in terms of multivariate polynomials (Remark 2).
* `fallingEulerOp_complex_eq_pow_mul_iteratedDeriv`,
  `fallingEulerOp_aeval_polynomial_eq_zero`: falling-factorial Euler operator and
  annihilation of complex polynomials (Remark 3).
* `IsRationalAffineFactor`, `IsMellinHypergeometricFactorPoly`, `mellinHypergeomNum`,
  `mellinAuxUPoly`, `mellinHypergeomDen`,
  `isMellinHypergeometricFactorPoly_mellinHypergeomNum`,
  `isMellinHypergeometricFactorPoly_mellinHypergeomDen`,
  `mellinGammaKernel_shift_eq_div`, `mellinGammaKernel_shift_mul_eq`:
  rational-affine factors and functional system (Equation (6)) for `mellinGammaKernel`.
* `mellinHypergeomAbscissa`, `mvMellinInv_mellinGammaKernel_shift_eq`,
  `mellinPrincipalSolution_rpow_hypergeometric_pde`: contour-shift invariance and
  Section 3 hypergeometric PDE system for `Z(x)^α` (`α > n₁ n`).

## Source correspondence

* Section 3, Equations (6)–(7) (``, ``), Remarks 2–3, lines 407–452

## Formalization Notes

* Equation (7) (``, line 428 of `arXiv:2110.00281v1`) prints `s_s^n y` instead of
  `x_s^n y` on the right-hand side; repaired here as `(x' s : ℂ) ^ n` and refuted for constant
  multiplier `1` in `Papers.arxiv_2110_00281.QuadraticHypergeometric`.
-/

@[expose] public section

namespace Papers.arxiv_2110_00281

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Real Topology ContDiff

/-! ### 1. General Mellin–Barnes Partial Differential System and Finite-Order Characterization -/

section GeneralSystem

/-- If `F : (Fin p → ℂ) → ℂ` has sub-sectorial exponential decay along `a + i ℝ^p` and along each
shifted contour `Function.update a s (a s + n) + i ℝ^p`, satisfies the polynomial difference
system `g_s(u) F(u + n e_s) = f_s(u) F(u)` along `a + i ℝ^p`, and `mvMellinInv` is invariant under
shifting each coordinate `a s` by `+ n`, then `y := mvMellinInv a F` is smooth on `posOrthant p`
and satisfies `evalNegPartialEuler (fSys s) y = evalNegPartialEuler (gSys s) (x_s^n y)` for every
`s : Fin p`. -/
theorem evalNegPartialEuler_mvMellinInv_system {p : ℕ} (a θ : Fin p → ℝ) (n : ℕ)
    (fSys gSys : Fin p → MvPolynomial (Fin p) ℂ) {F : (Fin p → ℂ) → ℂ}
    (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hmeas_sh : ∀ s : Fin p, AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦
        F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd_sh : ∀ s : Fin p, ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) →
      ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hrel : ∀ s : Fin p, ∀ᵐ t : Fin p → ℝ ∂volume,
      let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
      (MvPolynomial.aeval u (gSys s)) * F (Function.update u s (u s + (n : ℂ))) =
        (MvPolynomial.aeval u (fSys s)) * F u)
    (hshift : ∀ s : Fin p, ∀ {x : Fin p → ℝ}, x ∈ posOrthant p →
      mvMellinInv (Function.update a s (a s + n)) F x = mvMellinInv a F x) :
    ContDiffOn ℝ ⊤ (mvMellinInv a F) (posOrthant p) ∧
      ∀ (s : Fin p) {x : Fin p → ℝ}, x ∈ posOrthant p →
        evalNegPartialEuler (fSys s) (mvMellinInv a F) x =
          evalNegPartialEuler (gSys s)
            (fun x' : Fin p → ℝ ↦ (x' s : ℂ) ^ n * mvMellinInv a F x') x :=
  ⟨contDiffOn_mvMellinInv_of_exp_decay hθ_pos hmeas hbd, fun s {_} hx ↦
    (evalNegPartialEuler_mvMellinInv_pde_complex s a θ n (fSys s) (gSys s) hθ_pos hmeas hbd
      (hmeas_sh s) (hbd_sh s) (hrel s) (hshift s)).2.2 hx⟩

/-- Quotient-form variant of `evalNegPartialEuler_mvMellinInv_system` from
`F(u + n e_s) = (f_s(u) / g_s(u)) * F(u)` when `g_s(u) ≠ 0` along `a + i ℝ^p`. -/
theorem evalNegPartialEuler_mvMellinInv_system_div {p : ℕ} (a θ : Fin p → ℝ) (n : ℕ)
    (fSys gSys : Fin p → MvPolynomial (Fin p) ℂ) {F : (Fin p → ℂ) → ℂ}
    (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hmeas_sh : ∀ s : Fin p, AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦
        F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd_sh : ∀ s : Fin p, ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) →
      ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hg_ne : ∀ (s : Fin p) (t : Fin p → ℝ),
      MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) (gSys s) ≠ 0)
    (hdiv : ∀ (s : Fin p) (t : Fin p → ℝ),
      let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
      F (Function.update u s (u s + (n : ℂ))) =
        (MvPolynomial.aeval u (fSys s) / MvPolynomial.aeval u (gSys s)) * F u)
    (hshift : ∀ s : Fin p, ∀ {x : Fin p → ℝ}, x ∈ posOrthant p →
      mvMellinInv (Function.update a s (a s + n)) F x = mvMellinInv a F x) :
    ContDiffOn ℝ ⊤ (mvMellinInv a F) (posOrthant p) ∧
      ∀ (s : Fin p) {x : Fin p → ℝ}, x ∈ posOrthant p →
        evalNegPartialEuler (fSys s) (mvMellinInv a F) x =
          evalNegPartialEuler (gSys s)
            (fun x' : Fin p → ℝ ↦ (x' s : ℂ) ^ n * mvMellinInv a F x') x := by
  refine evalNegPartialEuler_mvMellinInv_system a θ n fSys gSys hθ_pos hmeas hbd hmeas_sh hbd_sh
    (fun s ↦ .of_forall fun t ↦ ?_) hshift
  let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
  change MvPolynomial.aeval u (gSys s) * F (Function.update u s (u s + (n : ℂ))) =
    MvPolynomial.aeval u (fSys s) * F u
  have hne : MvPolynomial.aeval u (gSys s) ≠ 0 := hg_ne s t
  have hd : F (Function.update u s (u s + (n : ℂ))) =
      (MvPolynomial.aeval u (fSys s) / MvPolynomial.aeval u (gSys s)) * F u := hdiv s t
  rw [hd, ← mul_assoc, mul_div_cancel₀ _ hne]

/-- A symbol `h : (Fin p → ℂ) → ℂ` is realized on the Mellin monomials `∏ k, x_k^(-u_k)` over
`posOrthant p` by a finite linear combination of iterated partial Euler operators `multiEulerIter α`
if and only if `h` is given by `MvPolynomial.aeval · P` for some polynomial
`P : MvPolynomial (Fin p) ℂ`. -/
theorem exists_finite_multiEulerIter_symbol_iff_exists_mvPolynomial {p : ℕ}
    (h : (Fin p → ℂ) → ℂ) :
    (∃ (S : Finset (Fin p →₀ ℕ)) (c : (Fin p →₀ ℕ) → ℂ),
      ∀ (u : Fin p → ℂ) {x : Fin p → ℝ}, x ∈ posOrthant p →
        (∑ α ∈ S, c α * multiEulerIter α (fun y ↦ ∏ k : Fin p, (y k : ℂ) ^ (-u k)) x) =
          h u * ∏ k : Fin p, (x k : ℂ) ^ (-u k)) ↔
      ∃ P : MvPolynomial (Fin p) ℂ, h = fun u ↦ MvPolynomial.aeval u P := by
  have hmono : ∀ (α : Fin p →₀ ℕ) (u : Fin p → ℂ) {x : Fin p → ℝ}, x ∈ posOrthant p →
      multiEulerIter α (fun y ↦ ∏ k : Fin p, (y k : ℂ) ^ (-u k)) x =
        MvPolynomial.aeval u (MvPolynomial.monomial α (1 : ℂ)) *
          ∏ k : Fin p, (x k : ℂ) ^ (-u k) := by
    intro α u x hx
    have h1 : evalNegPartialEuler (MvPolynomial.monomial α (1 : ℂ))
        (fun y ↦ (∏ k : Fin p, (y k : ℂ) ^ (-u k)) • (1 : ℂ)) x =
        multiEulerIter α (fun y ↦ ∏ k : Fin p, (y k : ℂ) ^ (-u k)) x := by
      classical
      rw [evalNegPartialEuler_apply, MvPolynomial.support_monomial]
      simp only [one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial,
        smul_eq_mul, one_mul, mul_one]
    have h2 := evalNegPartialEuler_cpow_monomial (MvPolynomial.monomial α (1 : ℂ)) u (1 : ℂ) hx
    rw [h1] at h2
    simpa only [smul_eq_mul, mul_one] using h2
  constructor
  · rintro ⟨S, c, hS⟩
    refine ⟨∑ α ∈ S, MvPolynomial.monomial α (c α), ?_⟩
    ext u
    have hx1 : (fun _ : Fin p ↦ (1 : ℝ)) ∈ posOrthant p :=
      mem_posOrthant_iff.mpr fun _ ↦ one_pos
    have heval := hS u hx1
    have hprod1 : (∏ k : Fin p, ((1 : ℝ) : ℂ) ^ (-u k)) = 1 := by simp
    rw [hprod1, mul_one] at heval
    rw [← heval, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcm : MvPolynomial.monomial α (c α) = c α • MvPolynomial.monomial α (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmono α u hx1, hprod1, mul_one, hcm, map_smul, smul_eq_mul]
  · rintro ⟨P, rfl⟩
    refine ⟨P.support, fun α ↦ P.coeff α, fun u {_} hx ↦ ?_⟩
    have h1 := evalNegPartialEuler_cpow_monomial P u (1 : ℂ) hx
    simpa only [evalNegPartialEuler_apply, smul_eq_mul, mul_one] using h1

end GeneralSystem

/-! ### 2. Falling-Factorial Euler Operator and Polynomial Annihilation -/

section Remark3

/-- On `(0, ∞)`, the `m`-fold falling-factorial Euler operator satisfies
`fallingEulerOp m g x = (x : ℂ) ^ m * iteratedDeriv m g x`. -/
theorem fallingEulerOp_complex_eq_pow_mul_iteratedDeriv (m : ℕ) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    fallingEulerOp m g x = (x : ℂ) ^ m * iteratedDeriv m g x :=
  fallingEulerOp_eq_pow_mul_iteratedDeriv_complex m hg hx

private lemma contDiff_polynomial_ofReal (P : Polynomial ℂ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ P.eval (t : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add] using hP.add hQ
  | monomial k c =>
    have hpow : ContDiff ℝ ⊤ (fun t : ℝ ↦ c * (t : ℂ) ^ k) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)
    simpa only [Polynomial.eval_monomial] using hpow

private lemma iteratedDeriv_polynomial_ofReal (m : ℕ) (P : Polynomial ℂ) :
    iteratedDeriv m (fun t : ℝ ↦ P.eval (t : ℂ)) =
      fun t : ℝ ↦ (Polynomial.derivative^[m] P).eval (t : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    let Q := Polynomial.derivative^[m] P
    have hd_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).congr_deriv (by simp)
    have hd : HasDerivAt (fun s : ℝ ↦ Q.eval (s : ℂ)) (Q.derivative.eval (t : ℂ)) t := by
      simpa only [Function.comp_def, one_smul] using (Q.hasDerivAt (t : ℂ)).scomp t hd_ofReal
    exact hd.deriv

/-- Every complex polynomial `P : Polynomial ℂ` with `P.natDegree < m` is annihilated on `(0, ∞)` by
`fallingEulerOp m`. -/
theorem fallingEulerOp_aeval_polynomial_eq_zero {m : ℕ} {P : Polynomial ℂ}
    (hdeg : P.natDegree < m) {x : ℝ} (hx : 0 < x) :
    fallingEulerOp m (fun t : ℝ ↦ P.eval (t : ℂ)) x = 0 := by
  rw [fallingEulerOp_eq_pow_mul_iteratedDeriv_complex m (contDiff_polynomial_ofReal P).contDiffOn
      hx,
    iteratedDeriv_polynomial_ofReal m P, Polynomial.iterate_derivative_eq_zero hdeg]
  simp

end Remark3

/-! ### 3. Hypergeometric-Type Polynomials and Equation (6) for Mellin's Kernel -/

section HypergeometricPolynomials

/-- A multivariate polynomial `L ∈ ℂ[u_0, …, u_{p-1}]` is a rational-real affine factor if
`L = ∑ i, c_i u_i + a` for rational coefficients `c_i ∈ ℚ` and `a ∈ ℂ`. -/
def IsRationalAffineFactor {p : ℕ} (L : MvPolynomial (Fin p) ℂ) : Prop :=
  ∃ (c : Fin p → ℚ) (a : ℂ),
    L = (∑ i : Fin p, MvPolynomial.C ((c i : ℝ) : ℂ) * MvPolynomial.X i) + MvPolynomial.C a

/-- A multivariate polynomial `P ∈ ℂ[u_0, …, u_{p-1}]` is a finite product of rational-real affine
factors. -/
def IsMellinHypergeometricFactorPoly {p : ℕ} (P : MvPolynomial (Fin p) ℂ) : Prop :=
  ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin p) ℂ),
    (∀ k, IsRationalAffineFactor (L k)) ∧ P = ∏ k : Fin m, L k

theorem isRationalAffineFactor_def {p : ℕ} (L : MvPolynomial (Fin p) ℂ) :
    IsRationalAffineFactor L ↔
      ∃ (c : Fin p → ℚ) (a : ℂ),
        L = (∑ i : Fin p, MvPolynomial.C ((c i : ℝ) : ℂ) * MvPolynomial.X i) +
          MvPolynomial.C a := Iff.rfl

@[simp, grind =]
theorem isRationalAffineFactor_iff {p : ℕ} (L : MvPolynomial (Fin p) ℂ) :
    IsRationalAffineFactor L ↔
      ∃ (c : Fin p → ℚ) (a : ℂ),
        L = (∑ i : Fin p, MvPolynomial.C ((c i : ℝ) : ℂ) * MvPolynomial.X i) +
          MvPolynomial.C a := Iff.rfl

theorem isMellinHypergeometricFactorPoly_def {p : ℕ} (P : MvPolynomial (Fin p) ℂ) :
    IsMellinHypergeometricFactorPoly P ↔
      ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin p) ℂ),
        (∀ k, IsRationalAffineFactor (L k)) ∧ P = ∏ k : Fin m, L k := Iff.rfl

@[simp, grind =]
theorem isMellinHypergeometricFactorPoly_iff {p : ℕ} (P : MvPolynomial (Fin p) ℂ) :
    IsMellinHypergeometricFactorPoly P ↔
      ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin p) ℂ),
        (∀ k, IsRationalAffineFactor (L k)) ∧ P = ∏ k : Fin m, L k := Iff.rfl

private lemma isMellinHypergeometricFactorPoly_mul {p : ℕ} {P Q : MvPolynomial (Fin p) ℂ}
    (hP : IsMellinHypergeometricFactorPoly P) (hQ : IsMellinHypergeometricFactorPoly Q) :
    IsMellinHypergeometricFactorPoly (P * Q) := by
  rcases hP with ⟨m₁, L₁, hL₁, rfl⟩
  rcases hQ with ⟨m₂, L₂, hL₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append L₁ L₂, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hL₁ i
    · simpa using hL₂ j
  · symm
    rw [Fin.prod_univ_add]
    congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma isMellinHypergeometricFactorPoly_prod_range {p : ℕ} (m : ℕ)
    (L : ℕ → MvPolynomial (Fin p) ℂ) (hL : ∀ k < m, IsRationalAffineFactor (L k)) :
    IsMellinHypergeometricFactorPoly (∏ k ∈ Finset.range m, L k) := by
  refine ⟨m, fun k : Fin m ↦ L k.1, fun k ↦ hL k.1 k.2, ?_⟩
  exact (Fin.prod_univ_eq_prod_range L m).symm

/-- Numerator factor polynomial `f_s(u) = ∏_{k=0}^{n-1} (u_s + k)` for `mellinGammaKernel`. -/
noncomputable def mellinHypergeomNum {p : ℕ} (n : ℕ) (s : Fin p) : MvPolynomial (Fin p) ℂ :=
  ∏ k ∈ Finset.range n, (MvPolynomial.X s + MvPolynomial.C (k : ℂ))

/-- Auxiliary affine polynomial `u(X) = α / n - ∑ i, (n_i / n) X_i`. -/
noncomputable def mellinAuxUPoly {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) :
    MvPolynomial (Fin p) ℂ :=
  MvPolynomial.C ((α : ℂ) / (n : ℂ)) -
    ∑ i : Fin p, MvPolynomial.C ((nSeq i : ℂ) / (n : ℂ)) * MvPolynomial.X i

/-- Denominator factor polynomial
`g_s(u) = (∏_{j=0}^{n_s - 1} (u(X) - (j + 1))) * (∏_{m=0}^{n - n_s - 1} (u(X) + ∑ X_i + m + 1))`
for `mellinGammaKernel`. -/
noncomputable def mellinHypergeomDen {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (s : Fin p) :
    MvPolynomial (Fin p) ℂ :=
  (∏ j ∈ Finset.range (nSeq s),
      (mellinAuxUPoly α n nSeq - MvPolynomial.C ((j + 1 : ℕ) : ℂ))) *
    (∏ m ∈ Finset.range (n - nSeq s),
      (mellinAuxUPoly α n nSeq + (∑ i : Fin p, MvPolynomial.X i) +
        MvPolynomial.C ((m + 1 : ℕ) : ℂ)))

theorem mellinHypergeomNum_def {p : ℕ} (n : ℕ) (s : Fin p) :
    mellinHypergeomNum n s =
      ∏ k ∈ Finset.range n, (MvPolynomial.X s + MvPolynomial.C (k : ℂ)) := rfl

theorem mellinAuxUPoly_def {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) :
    mellinAuxUPoly α n nSeq =
      MvPolynomial.C ((α : ℂ) / (n : ℂ)) -
        ∑ i : Fin p, MvPolynomial.C ((nSeq i : ℂ) / (n : ℂ)) * MvPolynomial.X i := rfl

theorem mellinHypergeomDen_def {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (s : Fin p) :
    mellinHypergeomDen α n nSeq s =
      (∏ j ∈ Finset.range (nSeq s),
          (mellinAuxUPoly α n nSeq - MvPolynomial.C ((j + 1 : ℕ) : ℂ))) *
        (∏ m ∈ Finset.range (n - nSeq s),
          (mellinAuxUPoly α n nSeq + (∑ i : Fin p, MvPolynomial.X i) +
            MvPolynomial.C ((m + 1 : ℕ) : ℂ))) := rfl

@[simp, grind =]
theorem aeval_mellinAuxUPoly {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (u : Fin p → ℂ) :
    MvPolynomial.aeval u (mellinAuxUPoly α n nSeq) = mellinAuxU α n nSeq u := by
  simp [mellinAuxUPoly_def, mellinAuxU_apply]

@[simp, grind =]
theorem aeval_mellinHypergeomNum {p : ℕ} (n : ℕ) (s : Fin p) (u : Fin p → ℂ) :
    MvPolynomial.aeval u (mellinHypergeomNum n s) =
      ∏ k ∈ Finset.range n, (u s + (k : ℂ)) := by
  simp [mellinHypergeomNum_def]

@[simp, grind =]
theorem aeval_mellinHypergeomDen {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (s : Fin p)
    (u : Fin p → ℂ) :
    MvPolynomial.aeval u (mellinHypergeomDen α n nSeq s) =
      (∏ j ∈ Finset.range (nSeq s), (mellinAuxU α n nSeq u - ((j + 1 : ℕ) : ℂ))) *
        (∏ m ∈ Finset.range (n - nSeq s),
          (mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + ((m + 1 : ℕ) : ℂ))) := by
  rw [mellinHypergeomDen_def, map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, aeval_mellinAuxUPoly, MvPolynomial.aeval_C]
    simp
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [map_add, map_add, aeval_mellinAuxUPoly, map_sum, MvPolynomial.aeval_C]
    simp

/-- Every `mellinHypergeomNum n s` is a product of rational-real affine factors. -/
theorem isMellinHypergeometricFactorPoly_mellinHypergeomNum {p : ℕ} (n : ℕ) (s : Fin p) :
    IsMellinHypergeometricFactorPoly (mellinHypergeomNum n s) := by
  refine isMellinHypergeometricFactorPoly_prod_range n _ fun k _ ↦ ?_
  refine ⟨Pi.single s 1, (k : ℂ), ?_⟩
  rw [Finset.sum_eq_single s]
  · simp
  · intro i _ his; simp [Pi.single_eq_of_ne his]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Every `mellinHypergeomDen α n nSeq s` is a product of rational-real affine factors. -/
theorem isMellinHypergeometricFactorPoly_mellinHypergeomDen {p : ℕ} (α : ℝ) (n : ℕ)
    (nSeq : Fin p → ℕ) (s : Fin p) :
    IsMellinHypergeometricFactorPoly (mellinHypergeomDen α n nSeq s) := by
  rw [mellinHypergeomDen_def]
  refine isMellinHypergeometricFactorPoly_mul
    (isMellinHypergeometricFactorPoly_prod_range (nSeq s) _ fun j _ ↦ ?_)
    (isMellinHypergeometricFactorPoly_prod_range (n - nSeq s) _ fun m _ ↦ ?_)
  · refine ⟨fun i ↦ -(nSeq i : ℚ) / (n : ℚ), (α : ℂ) / (n : ℂ) - ((j + 1 : ℕ) : ℂ), ?_⟩
    rw [mellinAuxUPoly_def, map_sub]
    have hsum : (∑ i : Fin p, MvPolynomial.C (((-(nSeq i : ℚ) / (n : ℚ) : ℚ) : ℝ) : ℂ) *
          MvPolynomial.X i) =
        -∑ i : Fin p, MvPolynomial.C ((nSeq i : ℂ) / (n : ℂ)) * MvPolynomial.X i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : (((-(nSeq i : ℚ) / (n : ℚ) : ℚ) : ℝ) : ℂ) = -((nSeq i : ℂ) / (n : ℂ)) := by
        push_cast; ring
      rw [hc, map_neg, neg_mul]
    rw [hsum]; ring
  · refine ⟨fun i ↦ 1 - (nSeq i : ℚ) / (n : ℚ), (α : ℂ) / (n : ℂ) + ((m + 1 : ℕ) : ℂ), ?_⟩
    rw [mellinAuxUPoly_def, map_add]
    have hsum : (∑ i : Fin p, MvPolynomial.C (((1 - (nSeq i : ℚ) / (n : ℚ) : ℚ) : ℝ) : ℂ) *
          MvPolynomial.X i) =
        (∑ i : Fin p, (MvPolynomial.X i : MvPolynomial (Fin p) ℂ)) -
          ∑ i : Fin p, MvPolynomial.C ((nSeq i : ℂ) / (n : ℂ)) * MvPolynomial.X i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : (((1 - (nSeq i : ℚ) / (n : ℚ) : ℚ) : ℝ) : ℂ) = 1 - (nSeq i : ℂ) / (n : ℂ) := by
        push_cast; ring
      rw [hc, map_sub, map_one, sub_mul, one_mul]
    rw [hsum]; ring

private lemma Gamma_add_nat_eq_prod : ∀ (m : ℕ) {z : ℂ}, (∀ k < m, z + (k : ℂ) ≠ 0) →
    Complex.Gamma (z + (m : ℂ)) = (∏ k ∈ Finset.range m, (z + (k : ℂ))) * Complex.Gamma z
  | 0, _, _ => by simp
  | m + 1, z, hz => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Complex.Gamma_add_one _ (hz m (Nat.lt_succ_self m)),
      Gamma_add_nat_eq_prod m (fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)), Finset.prod_range_succ]
    ring

private lemma mellinAuxU_update_add_nat {p n : ℕ} (hn : n ≠ 0) (α : ℝ) (nSeq : Fin p → ℕ)
    (s : Fin p) (u : Fin p → ℂ) :
    mellinAuxU α n nSeq (Function.update u s (u s + (n : ℂ))) =
      mellinAuxU α n nSeq u - (nSeq s : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mellinAuxU_apply, mellinAuxU_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ ((nSeq i : ℂ) / (n : ℂ)) * u i)
      (Finset.mem_univ s),
    Function.update_self]
  have htail : ∑ i ∈ Finset.univ.erase s,
        ((nSeq i : ℂ) / (n : ℂ)) * Function.update u s (u s + (n : ℂ)) i =
      ∑ i ∈ Finset.univ.erase s, ((nSeq i : ℂ) / (n : ℂ)) * u i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [htail]; field_simp [hnC]; ring

/-- Nonvanishing of `aeval u (mellinHypergeomDen α n nSeq s)` when `∀ i, 0 < (u i).re` and
`(nSeq s : ℝ) < (mellinAuxU α n nSeq u).re`. -/
theorem aeval_mellinHypergeomDen_ne_zero {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ)
    (s : Fin p) {u : Fin p → ℂ}
    (hu : ∀ i, 0 < (u i).re) (hu0 : (nSeq s : ℝ) < (mellinAuxU α n nSeq u).re) :
    MvPolynomial.aeval u (mellinHypergeomDen α n nSeq s) ≠ 0 := by
  rw [aeval_mellinHypergeomDen]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_)
  · intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
    have hj_cast : ((j + 1 : ℕ) : ℝ) ≤ (nSeq s : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj)
    linarith
  · intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_sum, Complex.natCast_re, Complex.zero_re] at hre
    have hsum_nn : 0 ≤ ∑ i : Fin p, (u i).re := Finset.sum_nonneg fun i _ ↦ (hu i).le
    have hns_nn : (0 : ℝ) ≤ nSeq s := Nat.cast_nonneg _
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    linarith

/-- Shifting `u s` by `+ n` multiplies `mellinGammaKernel α n nSeq u` by
`aeval u (mellinHypergeomNum n s) / aeval u (mellinHypergeomDen α n nSeq s)` whenever
`∀ i, nSeq i < n`, `∀ i, 0 < (u i).re`, and `(nSeq s : ℝ) < (mellinAuxU α n nSeq u).re`. -/
theorem mellinGammaKernel_shift_eq_div {p n : ℕ} {nSeq : Fin p → ℕ}
    (hLt : ∀ i, nSeq i < n) (α : ℝ) (s : Fin p) {u : Fin p → ℂ}
    (hu : ∀ i, 0 < (u i).re) (hu0 : (nSeq s : ℝ) < (mellinAuxU α n nSeq u).re) :
    mellinGammaKernel α n nSeq (Function.update u s (u s + (n : ℂ))) =
      (MvPolynomial.aeval u (mellinHypergeomNum n s) /
          MvPolynomial.aeval u (mellinHypergeomDen α n nSeq s)) *
        mellinGammaKernel α n nSeq u := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hLt s)
  have hden_ne := aeval_mellinHypergeomDen_ne_zero α n nSeq s hu hu0
  have haux_sh := mellinAuxU_update_add_nat hn α nSeq s u
  have hsum_sh :
      ∑ i : Fin p, Function.update u s (u s + (n : ℂ)) i = (∑ i : Fin p, u i) + (n : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ s), Function.update_self]
    rw [Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]; ring
  have hΓ_num : Complex.Gamma (u s + (n : ℂ)) =
      (∏ k ∈ Finset.range n, (u s + (k : ℂ))) * Complex.Gamma (u s) :=
    Gamma_add_nat_eq_prod n fun k _ h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [hu s, show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hprod_sh : (∏ i : Fin p, Complex.Gamma (Function.update u s (u s + (n : ℂ)) i)) =
      (∏ k ∈ Finset.range n, (u s + (k : ℂ))) * ∏ i : Fin p, Complex.Gamma (u i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ Complex.Gamma (u i)) (Finset.mem_univ s),
      Function.update_self, hΓ_num, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hΓ_aux : Complex.Gamma (mellinAuxU α n nSeq u) =
      (∏ j ∈ Finset.range (nSeq s), (mellinAuxU α n nSeq u - ((j + 1 : ℕ) : ℂ))) *
        Complex.Gamma (mellinAuxU α n nSeq u - (nSeq s : ℂ)) := by
    let z : ℂ := mellinAuxU α n nSeq u - (nSeq s : ℂ)
    have hstep := Gamma_add_nat_eq_prod (nSeq s) (z := z) fun k hk h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [z, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [show (k : ℝ) < (nSeq s : ℝ) from Nat.cast_lt.mpr hk]
    rw [show z + (nSeq s : ℂ) = mellinAuxU α n nSeq u from sub_add_cancel _ _,
      ← Finset.prod_range_reflect (fun k ↦ z + (k : ℂ)) (nSeq s)] at hstep
    rw [hstep]; congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < nSeq s := Finset.mem_range.mp hj
    have hcast_eq : ((nSeq s - 1 - j : ℕ) : ℂ) = (nSeq s : ℂ) - ((j + 1 : ℕ) : ℂ) :=
      eq_sub_of_add_eq (by exact_mod_cast (by omega : (nSeq s - 1 - j : ℕ) + (j + 1) = nSeq s))
    dsimp only [z]; rw [hcast_eq]; ring
  let W : ℂ := mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + 1
  have hW_sh : mellinAuxU α n nSeq (Function.update u s (u s + (n : ℂ))) +
      (∑ i : Fin p, Function.update u s (u s + (n : ℂ)) i) + 1 = W + ((n - nSeq s : ℕ) : ℂ) := by
    rw [haux_sh, hsum_sh, Nat.cast_sub (hLt s).le]; dsimp only [W]; ring
  have hΓ_den : Complex.Gamma (W + ((n - nSeq s : ℕ) : ℂ)) =
      (∏ m ∈ Finset.range (n - nSeq s),
        (mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + ((m + 1 : ℕ) : ℂ))) * Complex.Gamma W := by
    have hstep := Gamma_add_nat_eq_prod (n - nSeq s) (z := W) fun m _ h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [W, Complex.add_re, Complex.re_sum, Complex.one_re, Complex.natCast_re,
        Complex.zero_re] at hre
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hu i).le,
        show (0 : ℝ) ≤ nSeq s from Nat.cast_nonneg _, show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    rw [hstep]; congr 1
    exact Finset.prod_congr rfl fun m _ ↦ by dsimp only [W]; push_cast; ring
  have hW_ne : Complex.Gamma W ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
    simp only [W, Complex.add_re, Complex.re_sum, Complex.one_re]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hu i).le,
      show (0 : ℝ) ≤ nSeq s from Nat.cast_nonneg _]
  have hP1_ne : (∏ j ∈ Finset.range (nSeq s), (mellinAuxU α n nSeq u - ((j + 1 : ℕ) : ℂ))) ≠ 0 :=
    fun h0 ↦ hden_ne (by rw [aeval_mellinHypergeomDen, h0, zero_mul])
  have hP2_ne : (∏ m ∈ Finset.range (n - nSeq s),
      (mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + ((m + 1 : ℕ) : ℂ))) ≠ 0 :=
    fun h0 ↦ hden_ne (by rw [aeval_mellinHypergeomDen, h0, mul_zero])
  rw [mellinGammaKernel_apply, mellinGammaKernel_apply, hW_sh, haux_sh, hprod_sh,
    show mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + 1 = W from rfl,
    hΓ_den, hΓ_aux, aeval_mellinHypergeomNum, aeval_mellinHypergeomDen]
  field_simp [hP1_ne, hP2_ne, hW_ne]

/-- Cleared-denominator polynomial difference relation for `mellinGammaKernel` under
`u s ↦ u s + n`. -/
theorem mellinGammaKernel_shift_mul_eq {p n : ℕ} {nSeq : Fin p → ℕ}
    (hLt : ∀ i, nSeq i < n) (α : ℝ) (s : Fin p) {u : Fin p → ℂ}
    (hu : ∀ i, 0 < (u i).re) (hu0 : (nSeq s : ℝ) < (mellinAuxU α n nSeq u).re) :
    MvPolynomial.aeval u (mellinHypergeomDen α n nSeq s) *
        mellinGammaKernel α n nSeq (Function.update u s (u s + (n : ℂ))) =
      MvPolynomial.aeval u (mellinHypergeomNum n s) * mellinGammaKernel α n nSeq u := by
  have hden_ne := aeval_mellinHypergeomDen_ne_zero α n nSeq s hu hu0
  rw [mellinGammaKernel_shift_eq_div hLt α s hu hu0]
  field_simp [hden_ne]

end HypergeometricPolynomials

/-! ### 4. Section 3 Main Theorem: `Z(x)^α` Satisfies the Hypergeometric PDE System (`α > n₁ n`) -/

section MainPDETheorem

private lemma exists_vertical_strip_Gamma_global_bounds {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : σ₀ ≤ σ₁) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ b : ℝ,
      (c₂⁻¹) * (1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) ≤
        ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := Complex.exists_vertical_strip_Gamma_bounds σ₀ σ₁
  let K : Set (ℝ × ℝ) := Icc σ₀ σ₁ ×ˢ Icc (-1 : ℝ) 1
  have hK_ne : K.Nonempty := ⟨(σ₀, 0), ⟨le_rfl, hσ⟩, by norm_num⟩
  let q : ℝ × ℝ → ℝ := fun p ↦
    ‖Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ /
      ((1 + |p.2|) ^ (p.1 - 1 / 2) * Real.exp (-Real.pi * |p.2| / 2))
  have hre_pos : ∀ p ∈ K, 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re := fun p hp ↦ by
    have hp1 : σ₀ ≤ p.1 := hp.1.1
    have hre : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re = p.1 := by simp
    linarith
  have hq_cont : ContinuousOn q K := by
    refine ContinuousOn.div ?_ ?_ (fun p _ ↦
      mul_ne_zero (Real.rpow_pos_of_pos (by linarith [abs_nonneg p.2]) _).ne'
        (Real.exp_pos _).ne')
    · refine ContinuousOn.norm (fun p hp ↦ ?_)
      have hne : ∀ m : ℕ, (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        have hpos := hre_pos p hp
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      exact (ContinuousAt.comp (g := Complex.Gamma)
        (f := fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt
        (by fun_prop : Continuous fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * Complex.I).continuousAt
        ).continuousWithinAt
    · refine ContinuousOn.mul ?_
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_abs.comp continuous_snd)).div_const 2)).continuousOn
      exact ContinuousOn.rpow
        (continuousOn_const.add (continuous_abs.comp continuous_snd).continuousOn)
        (continuousOn_fst.sub continuousOn_const) fun p _ ↦ Or.inl (by linarith [abs_nonneg p.2])
  have hq_pos : ∀ p ∈ K, 0 < q p := fun p hp ↦
    div_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (hre_pos p hp)))
      (mul_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg p.2]) _) (Real.exp_pos _))
  obtain ⟨p_min, hp_minK, hp_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hq_cont
  obtain ⟨p_max, hp_maxK, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hq_cont
  let m_exp : ℝ := min 1 (min ((2 : ℝ) ^ (-(σ₀ - 1 / 2))) ((2 : ℝ) ^ (-(σ₁ - 1 / 2))))
  let M_exp : ℝ := max 1 (max ((2 : ℝ) ^ (-(σ₀ - 1 / 2))) ((2 : ℝ) ^ (-(σ₁ - 1 / 2))))
  have hm_pos : 0 < m_exp := lt_min zero_lt_one
    (lt_min (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos zero_lt_two _))
  let c₁ : ℝ := min (q p_min) (k₁ * m_exp)
  let c₂ : ℝ := max (max (q p_max) (k₂ * M_exp)) c₁⁻¹
  have hc₁_pos : 0 < c₁ := lt_min (hq_pos p_min hp_minK) (mul_pos hk₁ hm_pos)
  have hc₂_pos : 0 < c₂ := lt_max_of_lt_right (inv_pos.mpr hc₁_pos)
  have hc₂_inv : c₂⁻¹ ≤ c₁ := (inv_le_comm₀ hc₂_pos hc₁_pos).mpr (le_max_right _ _)
  refine ⟨c₂, hc₂_pos, fun σ hσ_mem b ↦ ?_⟩
  have hden_pos : 0 < (1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg b]) _) (Real.exp_pos _)
  rcases le_or_gt |b| 1 with hb1 | hb1
  · have hb_mem : (σ, b) ∈ K := ⟨hσ_mem, abs_le.mp hb1⟩
    rw [mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_right (hc₂_inv.trans (min_le_left _ _)) hden_pos.le).trans
        ((le_div_iff₀ hden_pos).mp (hp_min hb_mem)),
      ((div_le_iff₀ hden_pos).mp (hp_max hb_mem)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hden_pos.le)⟩
  · obtain ⟨ht_lo, ht_hi⟩ := hk σ hσ_mem b hb1.le
    have hba : 0 < |b| := by linarith
    have hratio1 : 1 ≤ (1 + |b|) / |b| := (one_le_div hba).mpr (by linarith)
    have hratio2 : (1 + |b|) / |b| ≤ 2 := (div_le_iff₀ hba).mpr (by linarith)
    have h1 : |b| ^ (σ - 1 / 2) =
        (((1 + |b|) / |b|) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2) := by
      rw [Real.div_rpow (by linarith) hba.le, Real.rpow_neg (by linarith), Real.rpow_neg hba.le]
      field_simp
    have hpow_lo : m_exp ≤ ((1 + |b|) / |b|) ^ (-(σ - 1 / 2)) := by
      rcases le_or_gt 0 (-(σ - 1 / 2)) with hs | hs
      · exact (min_le_left _ _).trans (Real.one_le_rpow hratio1 hs)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hσ_mem.2])).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity) hratio2 hs.le))
    have hpow_hi : ((1 + |b|) / |b|) ^ (-(σ - 1 / 2)) ≤ M_exp := by
      rcases le_or_gt 0 (-(σ - 1 / 2)) with hs | hs
      · exact (Real.rpow_le_rpow (by positivity) hratio2 hs).trans
          ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hσ_mem.1])).trans
            ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hratio1 hs.le).trans (le_max_left _ _)
    rw [mul_assoc, mul_assoc]
    have hpow_lo' : m_exp * (1 + |b|) ^ (σ - 1 / 2) ≤ |b| ^ (σ - 1 / 2) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hpow_lo (Real.rpow_pos_of_pos (by linarith) _).le
    have hpow_hi' : |b| ^ (σ - 1 / 2) ≤ M_exp * (1 + |b|) ^ (σ - 1 / 2) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hpow_hi (Real.rpow_pos_of_pos (by linarith) _).le
    refine ⟨?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_right (hc₂_inv.trans (min_le_right _ _)) hden_pos.le).trans ?_
      rw [show (k₁ * m_exp) * ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) =
        k₁ * (m_exp * (1 + |b|) ^ (σ - 1 / 2)) * Real.exp (-Real.pi * |b| / 2) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_lo' hk₁.le)
        (Real.exp_pos _).le).trans ht_lo
    · refine ht_hi.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_hi' hk₂.le) (Real.exp_pos _).le).trans ?_)
      rw [show k₂ * (M_exp * (1 + |b|) ^ (σ - 1 / 2)) * Real.exp (-Real.pi * |b| / 2) =
        (k₂ * M_exp) * ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) by ring]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hden_pos.le

private lemma poly_mul_exp_neg_bounded_strip (r₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ≤ r₂, ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ r * Real.exp (-δ * x) ≤ K := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + x) ^ r₂ * Real.exp (-δ * x)) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r₂ δ hδ).mul_const (Real.exp δ)
    refine ((show Tendsto (fun y : ℝ ↦ y ^ r₂ * Real.exp (-δ * y) * Real.exp δ) atTop (𝓝 0)
      by simpa using hp).comp (tendsto_const_nhds.add_atTop tendsto_id :
        Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop)).congr fun x ↦ ?_
    dsimp only [Function.comp_apply]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp h1) 1 zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ r₂ * Real.exp (-δ * x)) (Icc 0 (max R 0)) :=
    ContinuousOn.mul ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦ by
      left; have : 0 ≤ x := hx.1; change 1 + x ≠ 0; linarith)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_right R 0)) hcont
  refine ⟨max 1 ((1 + x_max) ^ r₂ * Real.exp (-δ * x_max)), by positivity, fun r hr x hx ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hr)
    (Real.exp_pos _).le).trans ?_
  rcases le_total x (max R 0) with hxR | hxR
  · exact (hx_max ⟨hx, hxR⟩).trans (le_max_right _ _)
  · have hdist := hR x ((le_max_left R 0).trans hxR)
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.exp_pos _).le)] at hdist
    exact hdist.le.trans (le_max_left _ _)

private lemma exists_strip_exp_decay_mellinGammaKernel {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} (hα : 0 < α) (s₀ : Fin p) (a : Fin p → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc_le : c₁ ≤ c₂)
    (ha_other : ∀ i, i ≠ s₀ → 0 < a i)
    (hα_c₂ : 0 < α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s₀ c₂ i) :
    ∃ M : ℝ, ∀ σ ∈ Icc c₁ c₂, ∀ t : Fin p → ℝ,
      ‖mellinGammaKernel α n nSeq
          (fun i ↦ (Function.update a s₀ σ i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, (mellinSectorAngle n nSeq i / 2) * |t i|) := by
  have : Nonempty (Fin p) := ⟨s₀⟩
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hLt s₀)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let A_fn : ℝ → ℝ := fun σ ↦
    α / (n : ℝ) - ∑ i : Fin p, ((nSeq i : ℝ) / (n : ℝ)) * Function.update a s₀ σ i
  let C_fn : ℝ → ℝ := fun σ ↦
    α / (n : ℝ) + ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * Function.update a s₀ σ i + 1
  have hA_anti : ∀ {x y : ℝ}, x ≤ y → A_fn y ≤ A_fn x := fun {x y} hxy ↦
    sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by by_cases his : i = s₀ <;> [subst his; skip] <;> simp [*, Function.update_of_ne])
      (div_nonneg (Nat.cast_nonneg _) hn_pos.le)) _
  have hC_mono : ∀ {x y : ℝ}, x ≤ y → C_fn x ≤ C_fn y := fun {x y} hxy ↦ by
    dsimp only [C_fn]
    have hsum_le : ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * Function.update a s₀ x i ≤
        ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * Function.update a s₀ y i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by by_cases his : i = s₀ <;> [subst his; skip] <;> simp [*, Function.update_of_ne])
        (sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt i).le)))
    linarith
  have hA_min_pos : 0 < A_fn c₂ := by
    dsimp only [A_fn]
    have hsum : (∑ i : Fin p, (nSeq i : ℝ) * Function.update a s₀ c₂ i) / (n : ℝ) =
        ∑ i : Fin p, ((nSeq i : ℝ) / (n : ℝ)) * Function.update a s₀ c₂ i := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hsum, ← sub_div]; exact div_pos hα_c₂ hn_pos
  have hC_min_pos : 0 < C_fn c₁ := by
    dsimp only [C_fn]
    have hsum_nn : 0 ≤ ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * Function.update a s₀ c₁ i :=
      Finset.sum_nonneg fun i _ ↦ by
        have hnn : 0 ≤ 1 - (nSeq i : ℝ) / (n : ℝ) :=
          sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt i).le))
        by_cases his : i = s₀
        · subst his; simpa using mul_nonneg hnn hc₁.le
        · simpa [Function.update_of_ne his] using mul_nonneg hnn (ha_other i his).le
    linarith [div_pos hα hn_pos]
  obtain ⟨c₂A, hc₂A, hGA⟩ :=
    exists_vertical_strip_Gamma_global_bounds hA_min_pos (hA_anti hc_le)
  obtain ⟨c₂C, hc₂C, hGC⟩ :=
    exists_vertical_strip_Gamma_global_bounds hC_min_pos (hC_mono hc_le)
  have hGs : ∀ i : Fin p, ∃ c₂i : ℝ, 0 < c₂i ∧ ∀ σ ∈ Icc c₁ c₂, ∀ b : ℝ,
      ‖Complex.Gamma ((Function.update a s₀ σ i : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂i * (1 + |b|) ^ (Function.update a s₀ σ i - 1 / 2) *
          Real.exp (-Real.pi * |b| / 2) := fun i ↦ by
    by_cases his : i = s₀
    · subst his
      obtain ⟨c₂i, hc₂i, h⟩ := exists_vertical_strip_Gamma_global_bounds hc₁ hc_le
      exact ⟨c₂i, hc₂i, fun σ hσ b ↦ by simpa using (h σ hσ b).2⟩
    · obtain ⟨_, c₂i, _, hc₂i, h⟩ := exists_vertical_Gamma_global_bounds (ha_other i his)
      exact ⟨c₂i, hc₂i, fun σ _ b ↦ by simpa [Function.update_of_ne his] using (h b).2⟩
  choose c₂s hc₂s_pos hGs_bd using hGs
  let δ : Fin p → ℝ := fun i ↦ mellinSectorAngle n nSeq i / 2
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ half_pos (mellinSectorAngle_pos hPos hLt i)
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ δ i / 3)
  have hδmin : 0 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    div_pos (hδ_pos i) (by norm_num)
  obtain ⟨KA, hKA0, hKA_raw⟩ := poly_mul_exp_neg_bounded_strip (max 0 (A_fn c₁ - 1 / 2)) hδmin
  obtain ⟨KC, hKC0, hKC_raw⟩ := poly_mul_exp_neg_bounded_strip (max 0 (-(C_fn c₁ - 1 / 2))) hδmin
  have hpoly_s : ∀ i : Fin p, ∃ Ki : ℝ, 0 ≤ Ki ∧ ∀ σ ∈ Icc c₁ c₂, ∀ τ : ℝ,
      (1 + |τ|) ^ (Function.update a s₀ σ i - 1 / 2) * Real.exp (-(δ i / 3) * |τ|) ≤ Ki :=
    fun i ↦ by
      have hδ3 : 0 < δ i / 3 := div_pos (hδ_pos i) (by norm_num)
      by_cases his : i = s₀
      · subst his
        obtain ⟨K, hK0, hK⟩ := poly_mul_exp_neg_bounded_strip (c₂ - 1 / 2) hδ3
        exact ⟨K, hK0, fun σ hσ τ ↦ by
          simpa using hK (σ - 1 / 2) (by linarith [hσ.2]) |τ| (abs_nonneg _)⟩
      · obtain ⟨K, hK0, hK⟩ := poly_mul_exp_neg_bounded_strip (a i - 1 / 2) hδ3
        exact ⟨K, hK0, fun σ _ τ ↦ by
          simpa [Function.update_of_ne his] using hK (a i - 1 / 2) le_rfl |τ| (abs_nonneg _)⟩
  choose Ks _ hKs using hpoly_s
  let c₁C : ℝ := c₂C⁻¹
  have hc₁C : 0 < c₁C := inv_pos.mpr hc₂C
  let M : ℝ := (α / (n : ℝ)) * (c₂A / c₁C) * (∏ i : Fin p, c₂s i) * KA * KC * (∏ i : Fin p, Ks i)
  refine ⟨M, fun σ hσ t ↦ ?_⟩
  let a' : Fin p → ℝ := Function.update a s₀ σ
  let u : Fin p → ℂ := fun i ↦ (a' i : ℂ) + (t i : ℂ) * Complex.I
  let A : ℝ := A_fn σ
  let B : ℝ := -∑ i : Fin p, ((nSeq i : ℝ) / (n : ℝ)) * t i
  let C : ℝ := C_fn σ
  let D : ℝ := ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * t i
  have hA_mem : A ∈ Icc (A_fn c₂) (A_fn c₁) := ⟨hA_anti hσ.2, hA_anti hσ.1⟩
  have hC_mem : C ∈ Icc (C_fn c₁) (C_fn c₂) := ⟨hC_mono hσ.1, hC_mono hσ.2⟩
  have hAB : mellinAuxU α n nSeq u = (A : ℂ) + (B : ℂ) * Complex.I := by
    rw [mellinAuxU_apply]
    have hcastA : (A : ℂ) = (α : ℂ) / (n : ℂ) -
        ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * (a' i : ℂ) := by
      dsimp only [A, A_fn, a']; push_cast; rfl
    have hcastB : (B : ℂ) = -∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * (t i : ℂ) := by
      dsimp only [B]; push_cast; rfl
    rw [hcastA, hcastB]; dsimp only [u]
    have hmulI : ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * ((a' i : ℂ) + (t i : ℂ) * Complex.I) =
        (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * (a' i : ℂ)) +
          (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * (t i : ℂ)) * Complex.I := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmulI]; ring
  have hCD : mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + 1 = (C : ℂ) + (D : ℂ) * Complex.I := by
    rw [hAB]
    have hcastC : (C : ℂ) = (A : ℂ) + (∑ i : Fin p, (a' i : ℂ)) + 1 := by
      have hr : C = A + (∑ i : Fin p, a' i) + 1 := by
        dsimp only [A, C, A_fn, C_fn, a']
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]; ring
      rw [hr]; push_cast; rfl
    have hcastD : (D : ℂ) = (B : ℂ) + ∑ i : Fin p, (t i : ℂ) := by
      have hr : D = B + ∑ i : Fin p, t i := by
        dsimp only [B, D]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]; ring
      rw [hr]; push_cast; rfl
    rw [hcastC, hcastD]; dsimp only [u]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  change ‖mellinGammaKernel α n nSeq u‖ ≤ M * Real.exp (-∑ i : Fin p, δ i * |t i|)
  rw [mellinGammaKernel_apply, hCD, hAB, norm_mul,
    norm_div (Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I) * ∏ i : Fin p, Complex.Gamma (u i)),
    norm_mul, norm_prod]
  have hpre : ‖(α : ℂ) / (n : ℂ)‖ = α / (n : ℝ) := by
    rw [show (α : ℂ) / (n : ℂ) = ((α / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_pos hα hn_pos).le]
  have hexp_δmin : Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) ≤
      Real.exp (-δmin * ∑ i : Fin p, |t i|) := Real.exp_le_exp.mpr <| by
    rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le (fun r ↦ δ r / 3) (Finset.mem_univ i))
        (abs_nonneg _)
  have hKA_t : (1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) ≤ KA := by
    have hB_le : |B| ≤ ∑ i : Fin p, |t i| := by
      dsimp only [B]; rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt i).le))
    rcases le_or_gt (A - 1 / 2) 0 with hAe | hAe
    · have h1 : (1 + |B|) ^ (A - 1 / 2) ≤ (1 + ∑ i : Fin p, |t i|) ^ (0 : ℝ) := by
        rw [Real.rpow_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg B]) hAe
      exact (mul_le_mul h1 hexp_δmin (Real.exp_pos _).le
        (Real.rpow_nonneg (by linarith [abs_nonneg B]) _)).trans
        (hKA_raw 0 (le_max_left _ _) _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · exact (mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hAe.le) hexp_δmin
        (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)).trans
        (hKA_raw (A - 1 / 2)
          ((by linarith [hA_mem.2] : A - 1 / 2 ≤ A_fn c₁ - 1 / 2).trans (le_max_right _ _))
          _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hKC_t : (1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) ≤ KC := by
    have hD_le : |D| ≤ ∑ i : Fin p, |t i| := by
      dsimp only [D]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hnn : 0 ≤ 1 - (nSeq i : ℝ) / (n : ℝ) :=
        sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt i).le))
      rw [abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by linarith [div_nonneg (Nat.cast_nonneg (nSeq i)) hn_pos.le])
    rcases le_or_gt (-(C - 1 / 2)) 0 with hCe | hCe
    · have h1 : (1 + |D|) ^ (-(C - 1 / 2)) ≤ (1 + ∑ i : Fin p, |t i|) ^ (0 : ℝ) := by
        rw [Real.rpow_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg D]) hCe
      exact (mul_le_mul h1 hexp_δmin (Real.exp_pos _).le
        (Real.rpow_nonneg (by linarith [abs_nonneg D]) _)).trans
        (hKC_raw 0 (le_max_left _ _) _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · exact (mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hCe.le) hexp_δmin
        (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)).trans
        (hKC_raw (-(C - 1 / 2))
          ((by linarith [hC_mem.1] : -(C - 1 / 2) ≤ -(C_fn c₁ - 1 / 2)).trans (le_max_right _ _))
          _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hdiv_bd : ‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ *
        (∏ i : Fin p, ‖Complex.Gamma (u i)‖) /
        ‖Complex.Gamma ((C : ℂ) + (D : ℂ) * Complex.I)‖ ≤
      (c₂A / c₁C) * (∏ i : Fin p, c₂s i) *
        ((1 + |B|) ^ (A - 1 / 2) * (1 + |D|) ^ (-(C - 1 / 2)) *
          (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2))) *
        Real.exp (-Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ i : Fin p, Real.pi * |t i| / 2) := by
    have hprod_s : ∏ i : Fin p, ‖Complex.Gamma (u i)‖ ≤
        (∏ i : Fin p, c₂s i) * (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2)) *
          Real.exp (-∑ i : Fin p, Real.pi * |t i| / 2) := by
      calc ∏ i : Fin p, ‖Complex.Gamma (u i)‖
          ≤ ∏ i : Fin p, (c₂s i * (1 + |t i|) ^ (a' i - 1 / 2) *
              Real.exp (-Real.pi * |t i| / 2)) :=
            Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hGs_bd i σ hσ (t i)
        _ = (∏ i : Fin p, c₂s i) * (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2)) *
              ∏ i : Fin p, Real.exp (-Real.pi * |t i| / 2) := by simp only [Finset.prod_mul_distrib]
        _ = _ := by
            congr 1; rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hc₂s_prod_nn : 0 ≤ ∏ i : Fin p, c₂s i := Finset.prod_nonneg fun i _ ↦ (hc₂s_pos i).le
    have hpt_prod_nn : 0 ≤ ∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _
    have hnum_le : ‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ *
          (∏ i : Fin p, ‖Complex.Gamma (u i)‖) ≤
        c₂A * (∏ i : Fin p, c₂s i) *
          ((1 + |B|) ^ (A - 1 / 2) * (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2))) *
          (Real.exp (-Real.pi * |B| / 2) * Real.exp (-∑ i : Fin p, Real.pi * |t i| / 2)) := by
      calc ‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ * (∏ i : Fin p, ‖Complex.Gamma (u i)‖)
          ≤ (c₂A * (1 + |B|) ^ (A - 1 / 2) * Real.exp (-Real.pi * |B| / 2)) *
              ((∏ i : Fin p, c₂s i) * (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2)) *
                Real.exp (-∑ i : Fin p, Real.pi * |t i| / 2)) :=
            mul_le_mul (hGA A hA_mem B).2 hprod_s (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg (mul_nonneg hc₂A.le (Real.rpow_nonneg (by linarith [abs_nonneg B]) _))
                (Real.exp_pos _).le)
        _ = _ := by ring
    have hden_pos : 0 < c₁C * (1 + |D|) ^ (C - 1 / 2) * Real.exp (-Real.pi * |D| / 2) :=
      mul_pos (mul_pos hc₁C (Real.rpow_pos_of_pos (by linarith [abs_nonneg D]) _))
        (Real.exp_pos _)
    have hnum_rhs_nn : 0 ≤ c₂A * (∏ i : Fin p, c₂s i) *
        ((1 + |B|) ^ (A - 1 / 2) * (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2))) *
        (Real.exp (-Real.pi * |B| / 2) * Real.exp (-∑ i : Fin p, Real.pi * |t i| / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc₂A.le hc₂s_prod_nn)
        (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg B]) _) hpt_prod_nn))
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine (div_le_div₀ hnum_rhs_nn hnum_le hden_pos (hGC C hC_mem D).1).trans (le_of_eq ?_)
    rw [Real.rpow_neg (by linarith [abs_nonneg D]),
      show -Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ i : Fin p, Real.pi * |t i| / 2 =
        (-Real.pi * |B| / 2) + (-∑ i : Fin p, Real.pi * |t i| / 2) - (-Real.pi * |D| / 2) by ring,
      Real.exp_sub, Real.exp_add]
    have h1D : (1 + |D|) ^ (C - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith [abs_nonneg D]) _).ne'
    have hexp_D : Real.exp (-Real.pi * |D| / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hc₁C.ne', h1D, hexp_D]
  have hexp_le :
      Real.exp (-Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ i : Fin p, Real.pi * |t i| / 2) ≤
      Real.exp (-∑ i : Fin p, δ i * |t i|) *
        (Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) *
          Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) *
          ∏ i : Fin p, Real.exp (-(δ i / 3) * |t i|)) := by
    have hB_nn : 0 ≤ Real.pi * |B| / 2 := by positivity
    have hD_le : Real.pi * |D| / 2 ≤
        ∑ i : Fin p, (Real.pi / 2) * (1 - (nSeq i : ℝ) / (n : ℝ)) * |t i| := by
      have habs : |D| ≤ ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * |t i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hnn : 0 ≤ 1 - (nSeq i : ℝ) / (n : ℝ) :=
          sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt i).le))
        rw [abs_mul, abs_of_nonneg hnn]
      calc Real.pi * |D| / 2 = (Real.pi / 2) * |D| := by ring
        _ ≤ (Real.pi / 2) * ∑ i : Fin p, (1 - (nSeq i : ℝ) / (n : ℝ)) * |t i| :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ∑ i : Fin p, (Real.pi / 2) * (1 - (nSeq i : ℝ) / (n : ℝ)) * |t i| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_diff : (∑ i : Fin p, (Real.pi / 2) * (1 - (nSeq i : ℝ) / (n : ℝ)) * |t i|) -
          ∑ i : Fin p, Real.pi * |t i| / 2 =
        -(∑ i : Fin p, 2 * δ i * |t i|) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [δ]; rw [mellinSectorAngle_apply]; field_simp [hn_pos.ne']; ring
    have hexp_core :
        -Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ i : Fin p, Real.pi * |t i| / 2 ≤
          -(∑ i : Fin p, 2 * δ i * |t i|) := by
      have h1 : Real.pi * |D| / 2 - ∑ i : Fin p, Real.pi * |t i| / 2 ≤
          -(∑ i : Fin p, 2 * δ i * |t i|) := by linarith [hD_le, hsum_diff]
      have h2 : -Real.pi * |B| / 2 = -(Real.pi * |B| / 2) := by ring
      rw [h2]; linarith [hB_nn, h1]
    refine (Real.exp_le_exp.mpr hexp_core).trans (le_of_eq ?_)
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum3 : ∑ i : Fin p, (-(δ i / 3) * |t i|) = -∑ i : Fin p, (δ i / 3) * |t i| := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_δ : (∑ i : Fin p, (δ i / 3) * |t i|) * 3 = ∑ i : Fin p, δ i * |t i| := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_2δ : ∑ i : Fin p, 2 * δ i * |t i| = 2 * ∑ i : Fin p, δ i * |t i| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum3, hsum_2δ]; linarith
  have hprod_coeff_nn : 0 ≤ (c₂A / c₁C) * (∏ i : Fin p, c₂s i) *
      ((1 + |B|) ^ (A - 1 / 2) * (1 + |D|) ^ (-(C - 1 / 2)) *
        (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2))) :=
    mul_nonneg (mul_nonneg (div_pos hc₂A hc₁C).le (Finset.prod_nonneg fun i _ ↦ (hc₂s_pos i).le))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg B]) _)
        (Real.rpow_nonneg (by linarith [abs_nonneg D]) _))
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _))
  calc ‖(α : ℂ) / (n : ℂ)‖ *
        (‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ *
          (∏ i : Fin p, ‖Complex.Gamma (u i)‖) /
          ‖Complex.Gamma ((C : ℂ) + (D : ℂ) * Complex.I)‖)
      ≤ (α / (n : ℝ)) * ((c₂A / c₁C) * (∏ i : Fin p, c₂s i) *
          ((1 + |B|) ^ (A - 1 / 2) * (1 + |D|) ^ (-(C - 1 / 2)) *
            (∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2))) *
          (Real.exp (-∑ i : Fin p, δ i * |t i|) *
            (Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) *
              Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) *
              ∏ i : Fin p, Real.exp (-(δ i / 3) * |t i|)))) := by
        rw [hpre]
        refine mul_le_mul_of_nonneg_left (hdiv_bd.trans ?_) (div_pos hα hn_pos).le
        exact mul_le_mul_of_nonneg_left hexp_le hprod_coeff_nn
    _ = (α / (n : ℝ)) * (c₂A / c₁C) * (∏ i : Fin p, c₂s i) *
          ((1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|)) *
          ((1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|)) *
          ((∏ i : Fin p, (1 + |t i|) ^ (a' i - 1 / 2)) *
            (∏ i : Fin p, Real.exp (-(δ i / 3) * |t i|))) *
          Real.exp (-∑ i : Fin p, δ i * |t i|) := by ring
    _ = (α / (n : ℝ)) * (c₂A / c₁C) * (∏ i : Fin p, c₂s i) *
          ((1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|)) *
          ((1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|)) *
          (∏ i : Fin p, ((1 + |t i|) ^ (a' i - 1 / 2) * Real.exp (-(δ i / 3) * |t i|))) *
          Real.exp (-∑ i : Fin p, δ i * |t i|) := by rw [← Finset.prod_mul_distrib]
    _ ≤ M * Real.exp (-∑ i : Fin p, δ i * |t i|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h3 : ∏ i : Fin p, ((1 + |t i|) ^ (a' i - 1 / 2) * Real.exp (-(δ i / 3) * |t i|)) ≤
            ∏ i : Fin p, Ks i :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.exp_pos _).le) fun i _ ↦ hKs i σ hσ (t i)
        have hconst_nn : 0 ≤ (α / (n : ℝ)) * (c₂A / c₁C) * (∏ i : Fin p, c₂s i) :=
          mul_nonneg (mul_nonneg (div_pos hα hn_pos).le (div_pos hc₂A hc₁C).le)
            (Finset.prod_nonneg fun i _ ↦ (hc₂s_pos i).le)
        have hA_nn : 0 ≤ (1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) :=
          mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg B]) _) (Real.exp_pos _).le
        have hC_nn : 0 ≤ (1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ i : Fin p, (δ i / 3) * |t i|) :=
          mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg D]) _) (Real.exp_pos _).le
        have hP_nn : 0 ≤ ∏ i : Fin p,
            ((1 + |t i|) ^ (a' i - 1 / 2) * Real.exp (-(δ i / 3) * |t i|)) :=
          Finset.prod_nonneg fun i _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
        dsimp only [M]
        refine mul_le_mul ?_ h3 hP_nn (mul_nonneg (mul_nonneg hconst_nn hKA0) hKC0)
        refine mul_le_mul ?_ hKC_t hC_nn (mul_nonneg hconst_nn hKA0)
        exact mul_le_mul_of_nonneg_left hKA_t hconst_nn

/-- Canonical vertical-line abscissa `a_i := (α - n₁ n) / (2 p n₁)` for `α > n₁ n`, placing both
`a` and every shifted contour `Function.update a s (a s + n)` inside the pole-free convergence
chamber `0 < α - ∑ i, n_i a_i`. -/
noncomputable def mellinHypergeomAbscissa {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (n : ℕ)
    (nSeq : Fin p → ℕ) : Fin p → ℝ :=
  fun _ ↦ (α - ((nSeq ⟨0, hp⟩ * n : ℕ) : ℝ)) / (2 * (p : ℝ) * (nSeq ⟨0, hp⟩ : ℝ))

theorem mellinHypergeomAbscissa_def {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) :
    mellinHypergeomAbscissa hp α n nSeq =
      fun _ ↦ (α - ((nSeq ⟨0, hp⟩ * n : ℕ) : ℝ)) / (2 * (p : ℝ) * (nSeq ⟨0, hp⟩ : ℝ)) := rfl

@[simp, grind =]
theorem mellinHypergeomAbscissa_apply {p : ℕ} (hp : 1 ≤ p) (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ)
    (i : Fin p) :
    mellinHypergeomAbscissa hp α n nSeq i =
      (α - ((nSeq ⟨0, hp⟩ * n : ℕ) : ℝ)) / (2 * (p : ℝ) * (nSeq ⟨0, hp⟩ : ℝ)) := rfl

/-- Positivity and shifted-chamber bounds for `mellinHypergeomAbscissa` when `α > n₁ n`. -/
theorem mellinHypergeomAbscissa_spec {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hAnti : StrictAnti nSeq) (hPos : ∀ i, 0 < nSeq i)
    {α : ℝ} (hα : ((nSeq ⟨0, hp⟩ * n : ℕ) : ℝ) < α) :
    let a := mellinHypergeomAbscissa hp α n nSeq
    (∀ i, 0 < a i) ∧
      0 < α - ∑ i : Fin p, (nSeq i : ℝ) * a i ∧
      ∀ s : Fin p, 0 < α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i := by
  intro a
  let i0 : Fin p := ⟨0, hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn0_pos : (0 : ℝ) < nSeq i0 := Nat.cast_pos.mpr (hPos i0)
  have hgap : 0 < α - ((nSeq i0 * n : ℕ) : ℝ) := sub_pos.mpr hα
  have ha_pos : ∀ i, 0 < a i := fun _ ↦
    div_pos hgap (mul_pos (mul_pos zero_lt_two hp_pos) hn0_pos)
  have hle_i0 : ∀ i : Fin p, (nSeq i : ℝ) ≤ (nSeq i0 : ℝ) := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with h0 | hgt
    · have hi : i = i0 := Fin.ext h0.symm; subst hi; exact le_rfl
    · exact Nat.cast_le.mpr (hAnti (show i0 < i from hgt)).le
  have hsum_le : ∑ i : Fin p, (nSeq i : ℝ) * a i ≤ (α - ((nSeq i0 * n : ℕ) : ℝ)) / 2 := by
    calc ∑ i : Fin p, (nSeq i : ℝ) * a i
        ≤ ∑ _i : Fin p, (nSeq i0 : ℝ) *
            ((α - ((nSeq i0 * n : ℕ) : ℝ)) / (2 * (p : ℝ) * (nSeq i0 : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle_i0 i) (ha_pos i).le
      _ = (p : ℝ) * ((nSeq i0 : ℝ) *
            ((α - ((nSeq i0 * n : ℕ) : ℝ)) / (2 * (p : ℝ) * (nSeq i0 : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (α - ((nSeq i0 * n : ℕ) : ℝ)) / 2 := by field_simp [hp_pos.ne', hn0_pos.ne']
  have hbase : 0 < α - ∑ i : Fin p, (nSeq i : ℝ) * a i := by
    linarith [show (0 : ℝ) ≤ ((nSeq i0 * n : ℕ) : ℝ) from Nat.cast_nonneg _]
  refine ⟨ha_pos, hbase, fun s ↦ ?_⟩
  have hupd_sum : ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i =
      (∑ i : Fin p, (nSeq i : ℝ) * a i) + (nSeq s : ℝ) * (n : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ (nSeq i : ℝ) * a i) (Finset.mem_univ s),
      Function.update_self]
    have htail : ∑ i ∈ Finset.univ.erase s, (nSeq i : ℝ) * Function.update a s (a s + n) i =
        ∑ i ∈ Finset.univ.erase s, (nSeq i : ℝ) * a i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [htail]; ring
  have hns_mul : (nSeq s : ℝ) * (n : ℝ) ≤ ((nSeq i0 * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (hle_i0 s) (Nat.cast_nonneg n)
  linarith

/-- Contour-shift invariance for `mvMellinInv · (mellinGammaKernel α n nSeq)` across
`[a s, a s + n]` whenever both endpoints lie in the pole-free chamber `0 < α - ∑ i, n_i a_i`. -/
theorem mvMellinInv_mellinGammaKernel_shift_eq {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} (s : Fin p) {a : Fin p → ℝ} (ha : ∀ i, 0 < a i)
    (hα_sh : 0 < α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i)
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    mvMellinInv (Function.update a s (a s + n)) (mellinGammaKernel α n nSeq) x =
      mvMellinInv a (mellinGammaKernel α n nSeq) x := by
  have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.zero_lt_of_lt s.isLt)
  have hns_pos : (0 : ℝ) < nSeq s := Nat.cast_pos.mpr (hPos s)
  have hchamber_a : 0 < α - ∑ i : Fin p, (nSeq i : ℝ) * a i := by
    have hle : ∑ i : Fin p, (nSeq i : ℝ) * a i ≤
        ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
        by_cases his : i = s
        · subst his; simp only [Function.update_self]; linarith [Nat.cast_nonneg (α := ℝ) n]
        · simp [Function.update_of_ne his]) (Nat.cast_nonneg _)
    linarith
  have hsum_a_pos : 0 < ∑ i : Fin p, (nSeq i : ℝ) * a i :=
    lt_of_lt_of_le (mul_pos hns_pos (ha s))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha i).le)
        (Finset.mem_univ s))
  have hα : 0 < α := by linarith
  let ε : ℝ := min (a s / 2)
    ((α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i) / (2 * (nSeq s : ℝ)))
  have hε_pos : 0 < ε := lt_min (half_pos (ha s)) (div_pos hα_sh (by positivity))
  let α_st : ℝ := a s - ε
  let β_st : ℝ := a s + (n : ℝ) + ε
  have hα_st_pos : 0 < α_st := by
    have : ε ≤ a s / 2 := min_le_left _ _; dsimp only [α_st]; linarith [ha s]
  have hc₁_mem : a s ∈ Ioo α_st β_st := ⟨by dsimp [α_st]; linarith, by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; dsimp [β_st]; linarith⟩
  have hc₂_mem : a s + (n : ℝ) ∈ Ioo α_st β_st := ⟨by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; dsimp [α_st]; linarith, by dsimp [β_st]; linarith⟩
  have hchamber_β : 0 < α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s β_st i := by
    have hdiff_sum : ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s β_st i =
        (∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i) + (nSeq s : ℝ) * ε := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase Finset.univ
          (fun i ↦ (nSeq i : ℝ) * Function.update a s (a s + n) i) (Finset.mem_univ s),
        Function.update_self, Function.update_self]
      have htail : ∑ i ∈ Finset.univ.erase s, (nSeq i : ℝ) * Function.update a s β_st i =
          ∑ i ∈ Finset.univ.erase s, (nSeq i : ℝ) * Function.update a s (a s + n) i :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
            Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [htail]; dsimp only [β_st]; ring
    have hε_le : (nSeq s : ℝ) * ε ≤
        (α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i) / 2 := by
      calc (nSeq s : ℝ) * ε
          ≤ (nSeq s : ℝ) * ((α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i) /
              (2 * (nSeq s : ℝ))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hns_pos.le
        _ = (α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s (a s + n) i) / 2 := by
            field_simp [hns_pos.ne']
    linarith
  obtain ⟨M, hM_bd⟩ := exists_strip_exp_decay_mellinGammaKernel hPos hLt hα s a
    (ha s) (by linarith [Nat.cast_nonneg (α := ℝ) n] : a s ≤ a s + (n : ℝ))
    (fun i _ ↦ ha i) hα_sh
  have hdiff_strip : ∀ t : Fin p → ℝ, DifferentiableOn ℂ (fun z : ℂ ↦ mellinGammaKernel α n nSeq
      (Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s z))
      {z : ℂ | α_st < z.re ∧ z.re < β_st} := by
    intro t z hz
    let U : ℂ → Fin p → ℂ := fun w ↦
      Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s w
    have hU_diff : ∀ i : Fin p, DifferentiableAt ℂ (fun w : ℂ ↦ U w i) z := fun i ↦ by
      by_cases his : i = s
      · subst his
        exact differentiableAt_id.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [U])
      · exact (differentiableAt_const ((a i : ℂ) + (t i : ℂ) * Complex.I)).congr_of_eventuallyEq
          (.of_forall fun w ↦ by simp [U, Function.update_of_ne his])
    have haux_diff : DifferentiableAt ℂ (fun w : ℂ ↦ mellinAuxU α n nSeq (U w)) z := by
      simp_rw [mellinAuxU_apply]
      exact (differentiableAt_const _).sub
        (DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_const _).mul (hU_diff i))
    have hden_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ mellinAuxU α n nSeq (U w) + (∑ i : Fin p, U w i) + 1) z :=
      (haux_diff.add (DifferentiableAt.fun_sum fun i _ ↦ hU_diff i)).add (differentiableAt_const _)
    have hnot_neg_nat : ∀ {w : ℂ}, 0 < w.re → ∀ m : ℕ, w ≠ -(m : ℂ) := fun {w} hw m hm ↦ by
      have hre := congrArg Complex.re hm; simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hUi_re : ∀ i : Fin p, 0 < (U z i).re := fun i ↦ by
      by_cases his : i = s
      · subst his; simp only [U, Function.update_self]; linarith [hz.1, hα_st_pos]
      · simp [U, Function.update_of_ne his, ha i]
    have haux_re : 0 < (mellinAuxU α n nSeq (U z)).re := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos s) (hLt s))
      have hre_eq : (mellinAuxU α n nSeq (U z)).re =
          (α - ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s z.re i) / (n : ℝ) := by
        rw [mellinAuxU_apply, sub_div, Finset.sum_div]; simp only [Complex.sub_re, Complex.re_sum]
        rw [show ((α : ℂ) / (n : ℂ)).re = α / (n : ℝ) by
          rw [show (α : ℂ) / (n : ℂ) = ((α / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ((nSeq i : ℂ) / (n : ℂ)) = (((nSeq i : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        by_cases his : i = s
        · subst his; simp only [U, Function.update_self]; ring
        · rw [show (U z i).re = a i by simp [U, Function.update_of_ne his],
            Function.update_of_ne his]; ring
      have hsum_lt : ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s z.re i ≤
          ∑ i : Fin p, (nSeq i : ℝ) * Function.update a s β_st i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          by_cases his : i = s
          · subst his; simp only [Function.update_self]; exact hz.2.le
          · simp [Function.update_of_ne his]) (Nat.cast_nonneg _)
      rw [hre_eq]; exact div_pos (by linarith) hn_pos
    have hden_re : 0 < (mellinAuxU α n nSeq (U z) + (∑ i : Fin p, U z i) + 1).re := by
      simp only [Complex.add_re, Complex.re_sum, Complex.one_re]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hUi_re i).le]
    have hΓ_prod : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i : Fin p, Complex.Gamma (U w i)) z := by
      have hind : ∀ S : Finset (Fin p),
          DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ S, Complex.Gamma (U w i)) z := fun S ↦ by
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert i S hiS ih =>
          simp_rw [Finset.prod_insert hiS]
          exact ((Complex.differentiableAt_Gamma _ (hnot_neg_nat (hUi_re i))).comp z
            (hU_diff i)).mul ih
      exact hind Finset.univ
    exact ((differentiableAt_const _).mul ((((Complex.differentiableAt_Gamma _
        (hnot_neg_nat haux_re)).comp z haux_diff).mul hΓ_prod).div
      ((Complex.differentiableAt_Gamma _ (hnot_neg_nat hden_re)).comp z hden_diff)
      (Complex.Gamma_ne_zero_of_re_pos hden_re))).differentiableWithinAt
  have hmeas₁ : AEStronglyMeasurable (fun t : Fin p → ℝ ↦ mellinGammaKernel α n nSeq
      (fun i ↦ (Function.update a s (a s) i : ℂ) + (t i : ℂ) * Complex.I)) volume := by
    simp only [Function.update_eq_self]
    exact (continuous_mellinGammaKernel_vertical hp hLt ha hchamber_a).aestronglyMeasurable
  have ha_sh_pos : ∀ i, 0 < Function.update a s (a s + (n : ℝ)) i := fun i ↦ by
    by_cases his : i = s
    · subst his; simp only [Function.update_self]; linarith [ha i, Nat.cast_nonneg (α := ℝ) n]
    · simp [Function.update_of_ne his, ha i]
  have hmeas₂ : AEStronglyMeasurable (fun t : Fin p → ℝ ↦ mellinGammaKernel α n nSeq
      (fun i ↦ (Function.update a s (a s + (n : ℝ)) i : ℂ) + (t i : ℂ) * Complex.I)) volume :=
    (continuous_mellinGammaKernel_vertical hp hLt ha_sh_pos hα_sh).aestronglyMeasurable
  have huIcc : uIcc (a s) (a s + (n : ℝ)) = Icc (a s) (a s + (n : ℝ)) :=
    uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Function.update_eq_self] using (mvMellinInv_coord_shift_of_exp_decay s a hc₁_mem
    hc₂_mem hx (fun i ↦ half_pos (mellinSectorAngle_pos hPos hLt i)) hdiff_strip hmeas₁ hmeas₂
    (fun σ hσ t ↦ hM_bd σ (huIcc ▸ hσ) t)).symm

/-- Whenever `1 ≤ p`, `StrictAnti nSeq`, `∀ i, 0 < nSeq i < n`, and `n₁ * n < α`, the `α`-th power
`Z(x)^α` of `mellinPrincipalSolution n nSeq` satisfies the generalized hypergeometric PDE system
`evalNegPartialEuler (mellinHypergeomNum n s) (Z^α) x =
evalNegPartialEuler (mellinHypergeomDen α n nSeq s) (x_s^n * Z^α) x` for every `s : Fin p` and
`x ∈ posOrthant p`. -/
theorem mellinPrincipalSolution_rpow_hypergeometric_pde {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hAnti : StrictAnti nSeq) (hPos : ∀ i, 0 < nSeq i)
    (hLt : ∀ i, nSeq i < n) {α : ℝ} (hα : ((nSeq ⟨0, hp⟩ * n : ℕ) : ℝ) < α)
    (s : Fin p) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    evalNegPartialEuler (mellinHypergeomNum n s)
        (fun x' ↦ ((mellinPrincipalSolution n nSeq x' ^ α : ℝ) : ℂ)) x =
      evalNegPartialEuler (mellinHypergeomDen α n nSeq s)
        (fun x' ↦ (x' s : ℂ) ^ n * ((mellinPrincipalSolution n nSeq x' ^ α : ℝ) : ℂ)) x := by
  set a := mellinHypergeomAbscissa hp α n nSeq
  obtain ⟨ha_pos, hchamber_a, hchamber_sh⟩ := mellinHypergeomAbscissa_spec hp hAnti hPos hα
  have ha_sh_pos : ∀ (r i : Fin p), 0 < Function.update a r (a r + n) i := fun r i ↦ by
    by_cases hir : i = r
    · subst hir; simp only [Function.update_self]; linarith [ha_pos i, Nat.cast_nonneg (α := ℝ) n]
    · rw [Function.update_of_ne hir]; exact ha_pos i
  have hrel : ∀ r : Fin p, ∀ᵐ t : Fin p → ℝ ∂volume,
      let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
      (MvPolynomial.aeval u (mellinHypergeomDen α n nSeq r)) *
          mellinGammaKernel α n nSeq (Function.update u r (u r + (n : ℂ))) =
        (MvPolynomial.aeval u (mellinHypergeomNum n r)) * mellinGammaKernel α n nSeq u :=
    fun r ↦ .of_forall fun t ↦ by
      dsimp only
      let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
      have hu_re : ∀ i, 0 < (u i).re := fun i ↦ (show (u i).re = a i by simp [u]) ▸ ha_pos i
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos r) (hLt r))
      have hre : (mellinAuxU α n nSeq u).re =
          (α - ∑ i : Fin p, (nSeq i : ℝ) * a i) / (n : ℝ) := by
        rw [mellinAuxU_apply, sub_div, Finset.sum_div]; simp only [Complex.sub_re, Complex.re_sum]
        rw [show ((α : ℂ) / (n : ℂ)).re = α / (n : ℝ) by
          rw [show (α : ℂ) / (n : ℂ) = ((α / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ((nSeq i : ℂ) / (n : ℂ)) = (((nSeq i : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          show (u i).re = a i by simp [u]]; ring
      have hupd_sum : ∑ i : Fin p, (nSeq i : ℝ) * Function.update a r (a r + n) i =
          (∑ i : Fin p, (nSeq i : ℝ) * a i) + (nSeq r : ℝ) * (n : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ (nSeq i : ℝ) * a i) (Finset.mem_univ r),
          Function.update_self]
        have htail : ∑ i ∈ Finset.univ.erase r, (nSeq i : ℝ) * Function.update a r (a r + n) i =
            ∑ i ∈ Finset.univ.erase r, (nSeq i : ℝ) * a i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [htail]; ring
      exact mellinGammaKernel_shift_mul_eq hLt α r hu_re
        (by rw [hre, lt_div_iff₀ hn_pos]; linarith [hchamber_sh r])
  have hsys := (evalNegPartialEuler_mvMellinInv_system a (mellinSectorAngle n nSeq) n
    (mellinHypergeomNum n) (mellinHypergeomDen α n nSeq) (mellinSectorAngle_pos hPos hLt)
    (continuous_mellinGammaKernel_vertical hp hLt ha_pos hchamber_a).aestronglyMeasurable
    (exists_exp_decay_mellinGammaKernel hp hPos hLt ha_pos hchamber_a)
    (fun r ↦ (continuous_mellinGammaKernel_vertical hp hLt (ha_sh_pos r)
      (hchamber_sh r)).aestronglyMeasurable)
    (fun r ↦ exists_exp_decay_mellinGammaKernel hp hPos hLt (ha_sh_pos r) (hchamber_sh r)) hrel
    (fun r {_} hy ↦ mvMellinInv_mellinGammaKernel_shift_eq hPos hLt r ha_pos
      (hchamber_sh r) hy)).2 s hx
  have hEq : Set.EqOn (mvMellinInv a (mellinGammaKernel α n nSeq))
      (fun x' ↦ ((mellinPrincipalSolution n nSeq x' ^ α : ℝ) : ℂ)) (posOrthant p) :=
    fun _ hx' ↦ mvMellinInv_mellinGammaKernel_eq hp hPos hLt ha_pos hchamber_a hx'
  have hEq_mul : Set.EqOn
      (fun x' : Fin p → ℝ ↦ (x' s : ℂ) ^ n * mvMellinInv a (mellinGammaKernel α n nSeq) x')
      (fun x' : Fin p → ℝ ↦ (x' s : ℂ) ^ n * ((mellinPrincipalSolution n nSeq x' ^ α : ℝ) : ℂ))
      (posOrthant p) := fun _ hx' ↦ by dsimp only; rw [hEq hx']
  rw [← evalNegPartialEuler_congr_open (mellinHypergeomNum n s) (isOpen_posOrthant p) hEq hx,
    ← evalNegPartialEuler_congr_open (mellinHypergeomDen α n nSeq s) (isOpen_posOrthant p)
      hEq_mul hx]
  exact hsys

end MainPDETheorem

end Papers.arxiv_2110_00281
