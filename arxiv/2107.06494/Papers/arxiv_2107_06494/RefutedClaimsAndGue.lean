module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Haritha, K. V. S. Shiv Chaitanya,
   "Random Matrices and Quantum Hamilton-Jacobi Method", arXiv:2107.06494 (v1),
   https://arxiv.org/abs/2107.06494, DOI: https://doi.org/10.1140/epjs/s11734-021-00363-y.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06494.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Refuted Claims, Calogero–Dyson Ground State, and GUE Slater Determinant Bridge

Formalizes (under standard Lean axioms) the standing non-vacuity witness, the repaired QHJ
polynomial ODE, refutations of literal claims in Sections 4–6, the multivariate
Calogero–Dyson $\beta = 2$ Vandermonde–Gaussian harmonic eigenfunction theorem, and the
Hermite Slater-determinant bridge to the GUE joint eigenvalue density from
*Random Matrices and Quantum Hamilton-Jacobi Method* (`arXiv:2107.06494v1`).

## Source correspondence and errata

Corresponds to `main.tex` (`arXiv:2107.06494v1`):
* `\label{dif11}`, Theorem 4: `qhj_polynomial_ode_repaired`, `literal_dif11_harmonic_refuted`,
  `sexticAnharmonic_groundState_schrodinger`, `theorem4_superpotential_poly_refuted`.
* `\label{ufiu5}`, Theorem 7: `theorem7_kirchhoff_poly_refuted`.
* `\label{ac1}`, Theorem 8: `dysonLogGasAction_deriv_update`,
  `dysonLogGasAction_critical_iff_kirchhoff`, `theorem8_action_gradient_refuted`,
  `theorem8_1d_action_refuted`.
* `\label{hamp}`, Theorem 9: `theorem9_literalTrH_beta_neg_i_refuted`,
  `theorem9_phase_schrodinger_complex_potential`, `theorem9_harmonic_purePhase_nonreal_potential`,
  `calogero_three_body_cyclic_identity`, `dyson_beta2_vandermonde_harmonic_eigenfunction`.
* `\label{qpc}`, Theorem 10: `theorem10_sum_formula_refuted`,
  `equation_opi_identically_zero`, `equation_hor1_det_refuted`, `hermite_vandermonde_det_eq`,
  `repaired_opi_product_eq_gueVandermondeDensity`,
  `hermite_slater_det_sq_eq_gueVandermondeDensity`, `gueDensity_eq_slaterDet_hermite`.
-/

public section

namespace Papers.arxiv_2107_06494

open ProbabilityTheory Filter Topology Set
open scoped ContDiff

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u : ℝ ↦ (f u : ℂ)) (f' : ℂ) x := by
  simpa [Function.comp_def] using (Complex.ofRealCLM.hasDerivAt (x := f x)).scomp x hf

private lemma hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
  hasDerivAt_ofReal_comp (hasDerivAt_id u)

private lemma hasDerivAt_ofReal_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ n) ((n : ℂ) * (u : ℂ) ^ (n - 1)) u := by
  convert (hasDerivAt_ofReal u).pow n using 1; simp

private lemma deriv_eq_of_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {s : Set ℝ} {t₀ : ℝ} {val : E} (hs : s ∈ 𝓝 t₀)
    (heq : ∀ t ∈ s, f t = g t) (hg : HasDerivAt g val t₀) : deriv f t₀ = val :=
  (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hs heq)).trans hg.deriv

private lemma hasDerivAt_log_abs_sub {c t₀ : ℝ} (hne : t₀ ≠ c) :
    HasDerivAt (fun t : ℝ ↦ Real.log |t - c|) ((t₀ - c)⁻¹) t₀ := by
  rw [show (fun t : ℝ ↦ Real.log |t - c|) = fun t ↦ Real.log ((t - c) ^ 2) / 2 from
    funext fun t ↦ by rw [← sq_abs, Real.log_pow]; ring]
  have hd : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (t₀ - c)) t₀ := by
    have h1 := (hasDerivAt_id t₀).sub_const c
    exact ((h1.fun_mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      sq (t - c))).congr_deriv (by simp; ring)
  convert (hd.log (pow_ne_zero 2 (sub_ne_zero.mpr hne))).div_const 2 using 1
  field_simp [sub_ne_zero.mpr hne]

private lemma coordPartial_differentiableAt_update {N : ℕ} {F : (Fin N → ℝ) → ℝ}
    {x : Fin N → ℝ} (j : Fin N) (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x j t)) (x j) :=
  DifferentiableAt.comp (x j) (by simpa [Function.update_eq_self] using hF)
    (differentiable_update_coord x j (x j))

private lemma hasDerivAt_update_coordPartial {N : ℕ} {F : (Fin N → ℝ) → ℝ}
    {x : Fin N → ℝ} (j : Fin N) (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t : ℝ ↦ F (Function.update x j t)) (coordPartial j F x) (x j) := by
  rw [coordPartial_eq_deriv_update]; exact (coordPartial_differentiableAt_update j hF).hasDerivAt

private lemma coordPartial_update_self {N : ℕ} (j : Fin N) (F : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) (t : ℝ) : coordPartial j F (Function.update x j t) =
      deriv (fun s : ℝ ↦ F (Function.update x j s)) t := by
  rw [coordPartial_eq_deriv_update, Function.update_self]; simp only [Function.update_idem]

private lemma contDiffAt_coordPartial {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℝ}
    {x : Fin N → ℝ} (hF : ContDiffAt ℝ 2 F x) : ContDiffAt ℝ 1 (coordPartial j F) x := by
  have heq : coordPartial j F =ᶠ[𝓝 x] fun y ↦ fderiv ℝ F y (Pi.single j 1) :=
    ((hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero).mono fun y hy ↦ by
      rw [coordPartial_apply, hy.lineDeriv_eq_fderiv]
  exact ((hF.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq heq

private lemma contDiff_one_coordPartial {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (coordPartial j F) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_coordPartial j (hF.contDiffAt (x := x))

private lemma deriv_poly_ofReal_apply (P : Polynomial ℂ) (y : ℝ) :
    deriv (fun z : ℝ ↦ P.eval (z : ℂ)) y = P.derivative.eval (y : ℂ) := by
  simpa [Function.comp_def] using ((P.hasDerivAt (y : ℂ)).scomp y (hasDerivAt_ofReal y)).deriv

private lemma deriv_deriv_poly_ofReal (P : Polynomial ℂ) (y : ℝ) :
    deriv (deriv (fun z : ℝ ↦ P.eval (z : ℂ))) y = P.derivative.derivative.eval (y : ℂ) := by
  rw [show deriv (fun z : ℝ ↦ P.eval (z : ℂ)) = fun z : ℝ ↦ P.derivative.eval (z : ℂ) from
    funext (deriv_poly_ofReal_apply P)]
  exact deriv_poly_ofReal_apply P.derivative y

private lemma eval_poly_eq_zero_forall_real_imp_zero {P : Polynomial ℂ}
    (h : ∀ x : ℝ, P.eval (x : ℂ) = 0) : P = 0 := by
  by_contra hP
  have hinj : Function.Injective (fun k : ℕ ↦ ((k : ℝ) : ℂ)) := fun _ _ hab ↦ by
    exact_mod_cast Complex.ofReal_injective hab
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (P.roots.toFinset.preimage (fun k : ℕ ↦ ((k : ℝ) : ℂ)) hinj.injOn)
  simp only [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hP] at hn
  exact hn (h (n : ℝ))

private lemma sum_filter_lt_branch {N : ℕ} {M : Type*} [AddCommMonoid M]
    (k : Fin N) (g : Fin N → M) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      (if p.1 = k then g p.2 else if p.2 = k then g p.1 else 0)) =
      ∑ j ∈ Finset.univ.erase k, g j := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 (i : Fin N) : (∑ j : Fin N, if i < j then
      (if i = k then g j else if j = k then g i else 0) else 0) =
      (if i = k then ∑ j : Fin N, (if k < j then g j else 0) else 0) +
        (if i < k then g i else 0) := by
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib, show Finset.univ.erase k = Finset.univ.filter (· ≠ k) by
    ext; simp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp [hlt, hlt.not_gt, hlt.ne]
  · simp
  · simp [hgt, hgt.not_gt, hgt.ne']

private lemma hasDerivAt_sum_sq_update {N : ℕ} (y : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, Function.update y j t i ^ 2) (2 * y j) (y j) := by
  convert HasDerivAt.fun_sum fun i _ ↦ (by
    by_cases hij : i = j
    · subst hij; simpa using hasDerivAt_pow 2 (y i)
    · simp [hij, hasDerivAt_const] :
    HasDerivAt (fun t : ℝ ↦ Function.update y j t i ^ 2)
      (if i = j then 2 * y j else 0) (y j)) using 1; simp

/-! ### 1. Standing-Hypothesis Non-Vacuity Witness -/

/-- Joint non-vacuity witness showing that the harmonic-oscillator ground state, the
2-particle Dyson log-gas stationary Gibbs density at `![-1, 1]`, and the `N = 2` GUE
Vandermonde density at `![0, 1]` are non-degenerate and simultaneously inhabited on canonical
carriers. -/
theorem standingSetup_nonempty :
    let V : ℝ → ℂ := fun y ↦ (y : ℂ) ^ 2 / 2
    let W : ℝ → ℂ := fun y ↦ (y : ℂ)
    let ψ : ℝ → ℂ := fun y ↦ Complex.exp (-((y : ℂ) ^ 2 / 2))
    let H : (Fin 2 → ℝ) → ℝ := dysonLogGasPotential (fun u : ℝ ↦ u ^ 2 / 2)
    let xFP : Fin 2 → ℝ := ![(-1 : ℝ), 1]
    let c₂ : ℝ := ProbabilityTheory.gueUnscaledNormConst 2 * (2 : ℝ) ^ (Nat.choose 2 2)
    let xGUE : Fin 2 → ℝ := ![(0 : ℝ), 1]
    (∀ y : ℝ, ψ y ≠ 0 ∧ susyLowering W ψ y = 0 ∧ schrodingerOp 1 1 V (1 / 2) ψ y = 0) ∧
      (H xFP = 1 - Real.log 2 ∧
        paperFokkerPlanckOp 2 (fun y j ↦ coordPartial j H y)
          (fun y ↦ Real.exp (-2 * H y)) xFP = 0) ∧
      (0 < c₂ ∧ 0 < gueVandermondeDensity c₂ xGUE) := by
  intro V W ψ H xFP c₂ xGUE
  have hψ₁ : ∀ y : ℝ, HasDerivAt ψ (-(y : ℂ) * ψ y) y := fun y ↦ by
    convert (((hasDerivAt_ofReal_pow 2 y).div_const 2).fun_neg.cexp) using 1; simp; ring
  have hψ₂ : ∀ y : ℝ, HasDerivAt (deriv ψ) (((y : ℂ) ^ 2 - 1) * ψ y) y := fun y ↦ by
    rw [show deriv ψ = fun t : ℝ ↦ -(t : ℂ) * ψ t from funext fun t ↦ (hψ₁ t).deriv]
    exact ((hasDerivAt_ofReal y).fun_neg.fun_mul (hψ₁ y)).congr_deriv (by ring)
  have hsho : ∀ y : ℝ,
      ψ y ≠ 0 ∧ susyLowering W ψ y = 0 ∧ schrodingerOp 1 1 V (1 / 2) ψ y = 0 := fun y ↦
    ⟨Complex.exp_ne_zero _, by rw [susyLowering_apply, (hψ₁ y).deriv]; simp only [W]; ring,
      by rw [schrodingerOp_apply, (hψ₂ y).deriv]; simp only [V]; ring⟩
  have hflt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  have hH_val : ∀ y : Fin 2 → ℝ,
      H y = (y 0 ^ 2 + y 1 ^ 2) / 2 - Real.log |y 0 - y 1| := fun y ↦ by
    rw [show H = dysonLogGasPotential (fun u : ℝ ↦ u ^ 2 / 2) from rfl,
      dysonLogGasPotential_apply, hflt, Finset.sum_singleton, Fin.sum_univ_two]; ring
  have hxFP_val : H xFP = 1 - Real.log 2 := by
    rw [hH_val]; simp [xFP, show |(-1 : ℝ) - 1| = 2 by norm_num]
  let U : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 < y 1}
  have hU : IsOpen U := isOpen_lt (continuous_apply 0) (continuous_apply 1)
  have hxFP_mem : xFP ∈ U := by change (-1 : ℝ) < 1; norm_num
  have hH_at : ∀ y ∈ U, ContDiffAt ℝ 2 H y := fun y (hy : y 0 < y 1) ↦
    (((((contDiff_apply ℝ (fun _ ↦ ℝ) 0).pow 2).add
      ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2)).div_const 2).contDiffAt.sub
      (((contDiff_apply ℝ (fun _ ↦ ℝ) 1).sub (contDiff_apply ℝ (fun _ ↦ ℝ) 0)).contDiffAt.log
        (sub_pos.mpr hy).ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by
        rw [hH_val, abs_of_neg (sub_neg.mpr hz), neg_sub])
  let P : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (-2 * H y)
  have hP_at : ContDiffAt ℝ 2 P xFP :=
    Real.contDiff_exp.contDiffAt.comp xFP (contDiffAt_const.mul (hH_at xFP hxFP_mem))
  have hflux_zero : ∀ y ∈ U, ∀ j : Fin 2,
      (1 / 2 : ℝ) * coordPartial j P y + coordPartial j H y * P y = 0 := fun y hy j ↦ by
    have hPy : coordPartial j P y =
        -(1 * Real.exp (-(2 * H y))) * coordPartial j (fun z ↦ 2 * H z) y := by
      rw [show P = fun z ↦ 1 * Real.exp (-(2 * H z)) from funext fun z ↦ by simp [P]]
      exact coordPartial_const_mul_exp_neg_at j 1 ((coordPartial_differentiableAt_update j
        ((hH_at y hy).differentiableAt two_ne_zero)).const_mul 2)
    rw [hPy, coordPartial_const_mul_at, show 1 * Real.exp (-(2 * H y)) = P y by simp [P]]; ring
  have hFP_zero : paperFokkerPlanckOp 2 (fun y j ↦ coordPartial j H y) P xFP = 0 := by
    rw [paperFokkerPlanckOp_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hd1 := (coordPartial_differentiableAt_update j
      ((contDiffAt_coordPartial j hP_at).differentiableAt one_ne_zero)).const_mul (1 / 2 : ℝ)
    have hd2 := (coordPartial_differentiableAt_update j
      ((contDiffAt_coordPartial j (hH_at xFP hxFP_mem)).differentiableAt one_ne_zero)).mul
      (coordPartial_differentiableAt_update j (hP_at.differentiableAt two_ne_zero))
    rw [← coordPartial_const_mul_at j (1 / 2 : ℝ) (coordPartial j P) xFP,
      ← coordPartial_add_at j hd1 hd2]
    exact coordPartial_eq_zero_of_eqOn_zero j hU (fun y hy ↦ hflux_zero y hy j) hxFP_mem
  have hc₂_pos : 0 < c₂ := mul_pos (ProbabilityTheory.gueUnscaledNormConst_pos 2) (by positivity)
  refine ⟨hsho, ⟨hxFP_val, hFP_zero⟩, hc₂_pos, ?_⟩
  rw [gueVandermondeDensity_apply, hflt, Finset.prod_singleton, Fin.prod_univ_two]
  simp only [xGUE, Matrix.cons_val_zero, Matrix.cons_val_one, show |(0 : ℝ) - 1| = 1 by norm_num]
  positivity

/-! ### 2. Repaired QHJ Polynomial ODE and Superpotential Refutations -/

/-- Exact factorization relating the Riccati QHJ operator at `p = -i f' / f + Q` ($\hbar = 1$,
$2m = 1$) to the repaired polynomial QHJ differential operator `qhjPolyOdeOp`. -/
theorem qhj_polynomial_ode_repaired {f Q V : ℝ → ℂ} {E : ℂ} {x : ℝ}
    (hf₁ : DifferentiableAt ℝ f x) (hf₂ : DifferentiableAt ℝ (deriv f) x)
    (hQ : DifferentiableAt ℝ Q x) (hfx : f x ≠ 0) :
    let p : ℝ → ℂ := fun y ↦ -Complex.I * (deriv f y / f y) + Q y
    qhjRiccatiOp (1 / 2) 1 V E p x = (f x)⁻¹ * qhjPolyOdeOp Q V E f x := by
  intro p
  have hp : HasDerivAt p (-Complex.I *
      ((deriv (deriv f) x * f x - deriv f x * deriv f x) / f x ^ 2) + deriv Q x) x :=
    ((hf₂.hasDerivAt.div hf₁.hasDerivAt hfx).const_mul (-Complex.I)).add hQ.hasDerivAt
  rw [qhjRiccatiOp_apply, qhjPolyOdeOp_apply, hp.deriv]
  dsimp only [p]; field_simp [hfx]; ring_nf; rw [Complex.I_sq]; ring

private lemma coeff_two_X_pow_mul_deriv {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) (k : ℕ) :
    (2 * Polynomial.X ^ k * P.derivative).coeff (P.natDegree + k - 1) =
      2 * (P.natDegree : ℂ) * P.leadingCoeff := by
  have hd : P.natDegree + k - 1 = (P.natDegree - 1) + k := by omega
  have hcast : ((P.natDegree - 1 : ℕ) : ℂ) + 1 = (P.natDegree : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hdeg
  rw [mul_assoc, Polynomial.coeff_ofNat_mul, hd, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, hcast, Polynomial.leadingCoeff]; ring

/-- Refutation of the literal QHJ polynomial ODE on the 1D harmonic oscillator: for every real
energy `E > 1`, no polynomial of degree at least `1` solves `literalQhjPolyOdeOp` everywhere on
`ℝ`. -/
theorem literal_dif11_harmonic_refuted {E : ℝ} (hE : 1 < E) (P : Polynomial ℂ)
    (hdeg : 1 ≤ P.natDegree) :
    ¬ ∀ x : ℝ, literalQhjPolyOdeOp (fun y ↦ Complex.I * (y : ℂ))
      (fun y ↦ (y : ℂ) ^ 2) (E : ℂ) (fun y ↦ P.eval (y : ℂ)) x = 0 := by
  intro h; let d : ℕ := P.natDegree
  let R : Polynomial ℂ :=
    -P.derivative.derivative - 2 * Polynomial.X * P.derivative + Polynomial.C (1 - (E : ℂ)) * P
  have hR : R = 0 := eval_poly_eq_zero_forall_real_imp_zero fun x ↦ by
    have hx := h x
    rw [literalQhjPolyOdeOp_apply, deriv_deriv_poly_ofReal P x, deriv_poly_ofReal_apply P x,
      show deriv (fun z : ℝ ↦ Complex.I * (z : ℂ)) x = Complex.I by
        simpa using ((hasDerivAt_ofReal x).const_mul Complex.I).deriv] at hx
    simp only [R, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C]
    have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq, neg_add_cancel]
    linear_combination hx - (2 * (x : ℂ) * P.derivative.eval (x : ℂ) +
      ((x : ℂ) ^ 2 - 1) * P.eval (x : ℂ)) * hI
  have h_d2 : P.derivative.derivative.coeff d = 0 := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < d + 2)]; simp
  have h_xd : (2 * Polynomial.X * P.derivative).coeff d = 2 * (d : ℂ) * P.leadingCoeff := by
    simpa [d] using coeff_two_X_pow_mul_deriv hdeg 1
  have hcoef := congrArg (fun q : Polynomial ℂ ↦ q.coeff d) hR
  simp only [R, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_zero, h_d2, h_xd, neg_zero, zero_sub] at hcoef
  rcases mul_eq_zero.mp (show (-2 * (d : ℂ) + (1 - (E : ℂ))) * P.leadingCoeff = 0 by
      rw [← hcoef, Polynomial.leadingCoeff]; ring) with hlin | hlead
  · have hre := congrArg Complex.re hlin; simp at hre
    linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hdeg]
  · exact (Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdeg) hlead

/-- Exact ground-state Schrödinger and SUSY-lowering verification for the sextic anharmonic
superpotential `W(x) = x^3` and `ψ₀(x) = exp(-x^4 / 4)`. -/
theorem sexticAnharmonic_groundState_schrodinger (x : ℝ) :
    let W : ℝ → ℂ := fun y ↦ (y : ℂ) ^ 3
    let V : ℝ → ℂ := fun y ↦ (y : ℂ) ^ 6 - 3 * (y : ℂ) ^ 2
    let ψ₀ : ℝ → ℂ := fun y ↦ Complex.exp (-((y : ℂ) ^ 4 / 4))
    ψ₀ x ≠ 0 ∧ susyLowering W ψ₀ x = 0 ∧ schrodingerOp (1 / 2) 1 V 0 ψ₀ x = 0 := by
  intro W V ψ₀
  have hψ₁ : ∀ y : ℝ, HasDerivAt ψ₀ (-((y : ℂ) ^ 3) * ψ₀ y) y := fun y ↦ by
    convert (((hasDerivAt_ofReal_pow 4 y).div_const 4).fun_neg.cexp) using 1; simp; ring
  have hψ₂ : HasDerivAt (deriv ψ₀) (((x : ℂ) ^ 6 - 3 * (x : ℂ) ^ 2) * ψ₀ x) x := by
    rw [show deriv ψ₀ = fun t : ℝ ↦ -((t : ℂ) ^ 3) * ψ₀ t from funext fun t ↦ (hψ₁ t).deriv]
    convert ((hasDerivAt_ofReal_pow 3 x).fun_neg.fun_mul (hψ₁ x)) using 1; simp; ring
  refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
  · rw [susyLowering_apply, (hψ₁ x).deriv]; simp only [W]; ring
  · rw [schrodingerOp_apply, hψ₂.deriv]; simp only [V]; norm_num

/-- Refutation of polynomial quantization for general superpotentials: for the sextic anharmonic
superpotential `W(x) = x^3`, `Q(x) = i x^3`, `V(x) = x^6 - 3 x^2`, and every energy `E : ℂ`, no
polynomial `P` of degree at least `1` satisfies `qhjPolyOdeOp Q V E P x = 0` for all `x : ℝ`. -/
theorem theorem4_superpotential_poly_refuted (E : ℂ) (P : Polynomial ℂ)
    (hdeg : 1 ≤ P.natDegree) :
    ¬ ∀ x : ℝ, qhjPolyOdeOp (fun y ↦ Complex.I * (y : ℂ) ^ 3)
      (fun y ↦ (y : ℂ) ^ 6 - 3 * (y : ℂ) ^ 2) E (fun y ↦ P.eval (y : ℂ)) x = 0 := by
  intro h; let d : ℕ := P.natDegree
  let R : Polynomial ℂ :=
    -P.derivative.derivative + 2 * Polynomial.X ^ 3 * P.derivative - Polynomial.C E * P
  have hR : R = 0 := eval_poly_eq_zero_forall_real_imp_zero fun x ↦ by
    have hx := h x
    rw [qhjPolyOdeOp_apply, deriv_deriv_poly_ofReal P x, deriv_poly_ofReal_apply P x,
      show deriv (fun z : ℝ ↦ Complex.I * (z : ℂ) ^ 3) x = 3 * Complex.I * (x : ℂ) ^ 2 by
        rw [((hasDerivAt_ofReal_pow 3 x).const_mul Complex.I).deriv]; norm_num; ring] at hx
    simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq, neg_add_cancel]
    linear_combination hx + (2 * (x : ℂ) ^ 3 * P.derivative.eval (x : ℂ) +
      (3 * (x : ℂ) ^ 2 - (x : ℂ) ^ 6) * P.eval (x : ℂ)) * hI
  have h_d2 : P.derivative.derivative.coeff (d + 2) = 0 := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < d + 4)]; simp
  have h_x3 : (2 * Polynomial.X ^ 3 * P.derivative).coeff (d + 2) =
      2 * (d : ℂ) * P.leadingCoeff := by
    simpa [d] using coeff_two_X_pow_mul_deriv hdeg 3
  have hcoef := congrArg (fun q : Polynomial ℂ ↦ q.coeff (d + 2)) hR
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_zero, h_d2, h_x3,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < d + 2),
    neg_zero, zero_add, mul_zero, sub_zero] at hcoef
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    (Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
      simp only [h0, Polynomial.natDegree_zero] at hdeg; omega) hcoef

/-- Explicit 2-particle refutation of the Kirchhoff-to-classical-orthogonal-polynomial reduction:
for `W(x) = x^3`, `x = ![-2^{-1/4}, 2^{-1/4}]` solves the stationary Kirchhoff system, while
its nodal polynomial `X^2 - 2^{-1/2}` satisfies no second-order ODE
`-f''(y) + 2 y^3 f'(y) + C₀ f(y) = 0` on `ℝ` for any constant `C₀ : ℂ`. -/
theorem theorem7_kirchhoff_poly_refuted :
    let a : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    let x : Fin 2 → ℝ := ![-a, a]
    let f : Polynomial ℂ :=
      Polynomial.X ^ 2 - Polynomial.C (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    (x 0 < x 1 ∧ f = ∏ k : Fin 2, (Polynomial.X - Polynomial.C (x k : ℂ))) ∧
      (∀ k : Fin 2, ∑ j ∈ Finset.univ.erase k,
        (-Complex.I) * ((x k : ℂ) - x j)⁻¹ + Complex.I * (x k : ℂ) ^ 3 = 0) ∧
      (∀ C₀ : ℂ, ¬ ∀ y : ℝ,
        -deriv (deriv (fun z : ℝ ↦ f.eval (z : ℂ))) y +
          2 * (y : ℂ) ^ 3 * deriv (fun z : ℝ ↦ f.eval (z : ℂ)) y +
          C₀ * f.eval (y : ℂ) = 0) := by
  intro a x f
  have ha_pos : 0 < a := Real.rpow_pos_of_pos zero_lt_two _
  have ha2 : a ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have ha4 : 2 * a ^ 4 = 1 := by
    rw [show a ^ 4 = (2 : ℝ) ^ (-1 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num, Real.rpow_neg_one]
    norm_num
  have hx0c : (x 0 : ℂ) = -(a : ℂ) := by change ((-a : ℝ) : ℂ) = _; push_cast; rfl
  have hx1c : (x 1 : ℂ) = (a : ℂ) := rfl
  have hnodal : f = ∏ k : Fin 2, (Polynomial.X - Polynomial.C (x k : ℂ)) := by
    have ha2c : (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (a : ℂ) ^ 2 := by exact_mod_cast ha2.symm
    dsimp only [f]; rw [Fin.prod_univ_two, hx0c, hx1c, ha2c]; simp only [map_neg, map_pow]; ring
  have hkir : ∀ k : Fin 2, ∑ j ∈ Finset.univ.erase k,
      (-Complex.I) * ((x k : ℂ) - x j)⁻¹ + Complex.I * (x k : ℂ) ^ 3 = 0 := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have ha4_c : 2 * (a : ℂ) ^ 4 = 1 := by exact_mod_cast ha4
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, hx0c, hx1c,
        show (-Complex.I) * (-(a : ℂ) - a)⁻¹ + Complex.I * (-(a : ℂ)) ^ 3 =
          Complex.I * (1 - 2 * (a : ℂ) ^ 4) / (2 * a) by field_simp [ha_c]; ring, ha4_c]; simp
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton, hx0c, hx1c,
        show (-Complex.I) * ((a : ℂ) - -a)⁻¹ + Complex.I * (a : ℂ) ^ 3 =
          Complex.I * (2 * (a : ℂ) ^ 4 - 1) / (2 * a) by field_simp [ha_c]; ring, ha4_c]; simp
  have hno_ode : ∀ C₀ : ℂ, ¬ ∀ y : ℝ,
      -deriv (deriv (fun z : ℝ ↦ f.eval (z : ℂ))) y +
        2 * (y : ℂ) ^ 3 * deriv (fun z : ℝ ↦ f.eval (z : ℂ)) y +
        C₀ * f.eval (y : ℂ) = 0 := fun C₀ h ↦ by
    let R : Polynomial ℂ :=
      -f.derivative.derivative + 2 * Polynomial.X ^ 3 * f.derivative + Polynomial.C C₀ * f
    have hR : R = 0 := eval_poly_eq_zero_forall_real_imp_zero fun y ↦ by
      have hy := h y; rw [deriv_deriv_poly_ofReal f y, deriv_poly_ofReal_apply f y] at hy
      simpa [R] using hy
    have hf1 : f.derivative = 2 * Polynomial.X := by simp [f]; norm_num
    have hf2 : f.derivative.derivative = 2 * 1 := by
      rw [hf1, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
        Polynomial.derivative_X, zero_mul, zero_add]
    have hcoef := congrArg (fun q : Polynomial ℂ ↦ q.coeff 4) hR
    simp only [R, hf2, show 2 * Polynomial.X ^ 3 * f.derivative = 4 * Polynomial.X ^ 4 by
      rw [hf1]; ring, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_zero,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, f, Polynomial.coeff_sub, Polynomial.coeff_C] at hcoef
    norm_num at hcoef
  exact ⟨⟨by change -a < a; linarith, hnodal⟩, hkir, hno_ode⟩

/-! ### 3. Action Gradient Equivalence and Refutations -/

/-- Exact coordinate derivative of the repaired Dyson log-gas action `dysonLogGasAction U` at
a configuration `x` with distinct coordinates. -/
theorem dysonLogGasAction_deriv_update {n : ℕ} {U W : ℝ → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i j : Fin n, i ≠ j → x i ≠ x j) (k : Fin n)
    (hU : HasDerivAt U (W (x k)) (x k)) :
    deriv (fun t : ℝ ↦ dysonLogGasAction U (Function.update x k t)) (x k) =
      ∑ j ∈ Finset.univ.erase k, (-Complex.I) * ((x k : ℂ) - x j)⁻¹ +
        Complex.I * (W (x k) : ℂ) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let logTerm : (Fin n × Fin n) → ℝ → ℂ := fun p t ↦
    (Real.log |Function.update x k t p.1 - Function.update x k t p.2| : ℂ)
  let logDerivAt : (Fin n × Fin n) → ℂ := fun p ↦
    if p.1 = k then ((x k : ℂ) - x p.2)⁻¹ else if p.2 = k then ((x k : ℂ) - x p.1)⁻¹ else 0
  have hlog_p : ∀ p ∈ S, HasDerivAt (logTerm p) (logDerivAt p) (x k) := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : p.1 = k
    · have h2 : p.2 ≠ k := by omega
      simpa [logTerm, logDerivAt, h1, h2] using
        hasDerivAt_ofReal_comp (hasDerivAt_log_abs_sub (hx k p.2 h2.symm))
    · by_cases h2 : p.2 = k
      · convert hasDerivAt_ofReal_comp (hasDerivAt_log_abs_sub (hx k p.1 (Ne.symm h1))) using 1
        · ext t; dsimp only [logTerm]
          rw [Function.update_of_ne h1, h2, Function.update_self, abs_sub_comm]
        · simp [logDerivAt, h1, h2]
      · simpa [logTerm, logDerivAt, h1, h2] using hasDerivAt_const (x k) _
  have hU_sum : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, (U (Function.update x k t j) : ℂ))
      (W (x k) : ℂ) (x k) := by
    convert HasDerivAt.fun_sum fun j _ ↦ (by
      by_cases hjk : j = k
      · subst hjk; simpa [Function.update_self] using hasDerivAt_ofReal_comp hU
      · simp [hjk, hasDerivAt_const] : HasDerivAt (fun t ↦ (U (Function.update x k t j) : ℂ))
          (if j = k then (W (x k) : ℂ) else 0) (x k)) using 1; simp
  have hd_action : HasDerivAt (fun t : ℝ ↦ dysonLogGasAction U (Function.update x k t))
      (-Complex.I * (∑ p ∈ S, logDerivAt p) + Complex.I * (W (x k) : ℂ)) (x k) := by
    convert ((HasDerivAt.fun_sum hlog_p).const_mul (-Complex.I)).add
      (hU_sum.const_mul Complex.I) using 1
    ext t; rw [dysonLogGasAction_apply]; simp [S, logTerm]
  rw [hd_action.deriv, sum_filter_lt_branch k (fun j ↦ ((x k : ℂ) - x j)⁻¹), Finset.mul_sum]

/-- Critical-point equivalence: a pairwise-distinct configuration `x` is critical for
`dysonLogGasAction U` in coordinate `k` if and only if it satisfies the `k`-th stationary
Kirchhoff equation. -/
theorem dysonLogGasAction_critical_iff_kirchhoff {n : ℕ} {U W : ℝ → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i j : Fin n, i ≠ j → x i ≠ x j) (k : Fin n)
    (hU : HasDerivAt U (W (x k)) (x k)) :
    deriv (fun t : ℝ ↦ dysonLogGasAction U (Function.update x k t)) (x k) = 0 ↔
      ∑ j ∈ Finset.univ.erase k, (-Complex.I) * ((x k : ℂ) - x j)⁻¹ +
        Complex.I * (W (x k) : ℂ) = 0 := by
  rw [dysonLogGasAction_deriv_update hx k hU]

/-- Counterexample and structural obstruction refuting the literal action formula `\label{ac1}`
(`i \sum_{i \ne j} \ln |x_k - x_j| + i \sum_j \int \mathcal{W}(x_j)\,dx_j`):
(1) at `n = 2`, `x = ![0, 1]`, `U(u) = u^2/2`, the symmetrized double-sum
`literalTheorem8ActionSymm` has partial derivative `-2i \ne +i`;
(2) for every `n ≥ 2` and every free index `k : Fin n`, the index set `i ≠ j` includes a pair
`(i, k)` hitting the singular difference `x_k - x_k = 0`. -/
theorem theorem8_action_gradient_refuted :
    let U : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let x : Fin 2 → ℝ := ![(0 : ℝ), 1]
    let rhs : ℂ :=
      ∑ j ∈ Finset.univ.erase (0 : Fin 2), (-Complex.I) * ((x 0 : ℂ) - x j)⁻¹ +
        Complex.I * (x 0 : ℂ)
    rhs = Complex.I ∧
      deriv (fun t : ℝ ↦ literalTheorem8ActionSymm U (Function.update x 0 t)) (x 0) =
        -2 * Complex.I ∧
      deriv (fun t : ℝ ↦ literalTheorem8ActionSymm U (Function.update x 0 t)) (x 0) ≠ rhs ∧
      ∀ n : ℕ, 2 ≤ n → ∀ k : Fin n,
        ∃ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), p.2 = k := by
  intro U x rhs
  have hx0 : x 0 = 0 := rfl
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hrhs : rhs = Complex.I := by
    simp only [rhs, he0, Finset.sum_singleton, hx0, show x 1 = 1 from rfl]; norm_num
  have hupd : ∀ t : ℝ, Function.update x 0 t = ![t, 1] := fun t ↦
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2 + 1 ^ 2 / 2 : ℝ)) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).add_const (1 ^ 2 / 2 : ℝ))
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.I *
      ((2 * Real.log (1 - t) + (t ^ 2 / 2 + 1 ^ 2 / 2) : ℝ) : ℂ)) (-2 * Complex.I) 0 := by
    convert (hasDerivAt_ofReal_comp ((h1.const_mul 2).add h2)).const_mul Complex.I using 1
    push_cast; ring
  have hsymm : deriv (fun t : ℝ ↦ literalTheorem8ActionSymm U (Function.update x 0 t)) (x 0) =
      -2 * Complex.I := by
    have heq : ∀ t < (1 : ℝ),
        literalTheorem8ActionSymm U (Function.update x 0 t) =
          Complex.I * ((2 * Real.log (1 - t) + (t ^ 2 / 2 + 1 ^ 2 / 2) : ℝ) : ℂ) := by
      intro t ht
      rw [hupd t, literalTheorem8ActionSymm_apply, Fin.sum_univ_two, he0, he1,
        Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two]
      simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_of_neg (sub_neg.mpr ht), neg_sub, abs_of_pos (sub_pos.mpr ht)]; push_cast; ring
    rw [hx0, (hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds zero_lt_one) heq)).deriv]
  refine ⟨hrhs, hsymm, ?_, fun n hn k ↦ ?_⟩
  · rw [hsymm, hrhs]; intro h; have := congrArg Complex.im h; norm_num at this
  · by_cases hk : k = ⟨0, by omega⟩
    · exact ⟨(⟨1, by omega⟩, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by rw [hk]; simp⟩, rfl⟩
    · exact ⟨(⟨0, by omega⟩, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun h ↦ hk h.symm⟩, rfl⟩

/-- Any spatially constant action `S : ℝ → ℂ` fails the 1D harmonic-oscillator QHJ Riccati
equation whenever `m ≠ 0`. -/
theorem theorem8_1d_action_refuted {m hbar E : ℂ} (hm : m ≠ 0) {S : ℝ → ℂ}
    (hconst : ∀ x y : ℝ, S x = S y) :
    ¬ ∀ x : ℝ, qhjRiccatiOp m hbar (fun y : ℝ ↦ (y : ℂ) ^ 2 / 2) E (deriv S) x = 0 := by
  have hd : deriv S = fun _ ↦ 0 := by
    rw [show S = fun _ ↦ S 0 from funext fun x ↦ hconst x 0]
    exact funext fun x ↦ deriv_const x _
  intro h; have h0 := h 0; have h1 := h 1
  simp only [hd, qhjRiccatiOp_apply, deriv_const, Complex.ofReal_zero,
    Complex.ofReal_one] at h0 h1
  apply hm; linear_combination h1 - h0

/-! ### 4. Pure-Phase Schrödinger Obstruction and Calogero–Dyson Ground State -/

/-- Counterexample refuting the literal `\beta = -i` substitution in the trace-Hamiltonian
expression: at `N = 2`, `V = 0`, `x = ![0, 2]`, the exponential evaluates to `2⁻¹ \ne 2`. -/
theorem theorem9_literalTrH_beta_neg_i_refuted :
    let β : ℂ := -Complex.I
    let V : ℝ → ℝ := fun _ ↦ 0
    let x : Fin 2 → ℝ := ![(0 : ℝ), 2]
    let val : ℂ := Complex.exp
      (-β * (-(∑ i : Fin 2, (V (x i) : ℂ)) - β * (Real.log |x 0 - x 1| : ℂ)))
    val = (2 : ℂ)⁻¹ ∧ val ≠ (2 : ℂ) := by
  intro β V x val
  have hval : val = (2 : ℂ)⁻¹ := by
    simp only [val, β, V, x, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      Finset.sum_const_zero, neg_zero, zero_sub]
    rw [show |(-2 : ℝ)| = 2 by norm_num,
      show -(-Complex.I) * -(-Complex.I * (Real.log 2 : ℂ)) = -(Real.log 2 : ℂ) by
        linear_combination (Real.log 2 : ℂ) * Complex.I_sq, Complex.exp_neg,
      ← Complex.ofReal_exp, Real.exp_log zero_lt_two]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Any pure-phase wave function `ψ(x) = C exp(i H(x))` (`C ≠ 0`, `H ∈ C²`) solving a
multivariate stationary Schrödinger equation `-(1/2) \Delta \psi + V_sch \psi = E \psi` with
real energy `E` forces `Im(V_sch x) = (1/2) \Delta H(x)`. -/
theorem theorem9_phase_schrodinger_complex_potential {N : ℕ} {C : ℂ} (hC : C ≠ 0)
    {H : (Fin N → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) {V_sch : (Fin N → ℝ) → ℂ} {E : ℝ}
    {x : Fin N → ℝ}
    (hsch : -(1 / 2 : ℂ) * ∑ j : Fin N,
        coordPartialC j (coordPartialC j (fun y ↦ C * Complex.exp (Complex.I * (H y : ℂ)))) x +
        V_sch x * (C * Complex.exp (Complex.I * (H x : ℂ))) =
      (E : ℂ) * (C * Complex.exp (Complex.I * (H x : ℂ)))) :
    (V_sch x).im = (1 / 2 : ℝ) *
      ∑ j : Fin N, coordPartial j (coordPartial j H) x := by
  let ψ : (Fin N → ℝ) → ℂ := fun y ↦ C * Complex.exp (Complex.I * (H y : ℂ))
  have hdψ_at (j : Fin N) (y : Fin N → ℝ) :
      HasDerivAt (fun t : ℝ ↦ ψ (Function.update y j t))
        (Complex.I * (coordPartial j H y : ℂ) * ψ y) (y j) := by
    convert (((hasDerivAt_ofReal_comp (hasDerivAt_update_coordPartial j
      (hH.differentiable two_ne_zero y))).const_mul Complex.I).cexp).const_mul C using 1
    dsimp only [ψ]; rw [Function.update_eq_self]; ring
  have hd1 (j : Fin N) :
      coordPartialC j ψ = fun y ↦ Complex.I * (coordPartial j H y : ℂ) * ψ y :=
    funext fun y ↦ by rw [coordPartialC_apply, (hdψ_at j y).deriv]
  have hd2 (j : Fin N) : coordPartialC j (coordPartialC j ψ) x =
      (Complex.I * (coordPartial j (coordPartial j H) x : ℂ) -
        (coordPartial j H x : ℂ) ^ 2) * ψ x := by
    rw [hd1 j, coordPartialC_apply]
    refine HasDerivAt.deriv ?_
    convert ((hasDerivAt_ofReal_comp (hasDerivAt_update_coordPartial j
      ((contDiff_one_coordPartial j hH).differentiable one_ne_zero x))).const_mul
        Complex.I).fun_mul (hdψ_at j x) using 1
    rw [Function.update_eq_self]; ring_nf; rw [Complex.I_sq]; ring
  have hV_eq : V_sch x = (E : ℂ) + (1 / 2 : ℂ) *
      ∑ j : Fin N, (Complex.I * (coordPartial j (coordPartial j H) x : ℂ) -
        (coordPartial j H x : ℂ) ^ 2) := by
    have hsum_d2 : ∑ j : Fin N, coordPartialC j (coordPartialC j ψ) x =
        (∑ j : Fin N, (Complex.I * (coordPartial j (coordPartial j H) x : ℂ) -
          (coordPartial j H x : ℂ) ^ 2)) * ψ x := by simp_rw [hd2, ← Finset.sum_mul]
    apply mul_right_cancel₀ (mul_ne_zero hC (Complex.exp_ne_zero _) : ψ x ≠ 0)
    linear_combination (hsch : -(1 / 2 : ℂ) * _ + V_sch x * ψ x = (E : ℂ) * ψ x) +
      (1 / 2 : ℂ) * hsum_d2
  rw [hV_eq, Complex.add_im, Complex.ofReal_im, zero_add,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Specialization of `theorem9_phase_schrodinger_complex_potential` to the harmonic quadratic
function `H(x) = (1/2) \sum_i x_i^2` for `N \ge 1`, yielding `Im(V_sch x) = N / 2 \ne 0`. -/
theorem theorem9_harmonic_purePhase_nonreal_potential {N : ℕ} (hN : 1 ≤ N) {C : ℂ} (hC : C ≠ 0)
    {V_sch : (Fin N → ℝ) → ℂ} {E : ℝ} (x : Fin N → ℝ)
    (hsch : let H : (Fin N → ℝ) → ℝ := fun y ↦ ∑ i : Fin N, y i ^ 2 / 2;
      -(1 / 2 : ℂ) * ∑ j : Fin N,
        coordPartialC j (coordPartialC j (fun y ↦ C * Complex.exp (Complex.I * (H y : ℂ)))) x +
        V_sch x * (C * Complex.exp (Complex.I * (H x : ℂ))) =
      (E : ℂ) * (C * Complex.exp (Complex.I * (H x : ℂ)))) :
    (V_sch x).im = (N : ℝ) / 2 ∧ V_sch x ∉ Set.range (Complex.ofReal : ℝ → ℂ) := by
  let H : (Fin N → ℝ) → ℝ := fun y ↦ ∑ i : Fin N, y i ^ 2 / 2
  have hH : ContDiff ℝ 2 H :=
    ContDiff.sum fun i _ ↦ ((contDiff_apply ℝ (fun _ ↦ ℝ) i).pow 2).div_const 2
  have hd1 : ∀ j : Fin N, coordPartial j H = fun y ↦ y j := fun j ↦ funext fun y ↦ by
    rw [coordPartial_eq_deriv_update, show (fun t : ℝ ↦ ∑ i : Fin N,
        Function.update y j t i ^ 2 / 2) = fun t ↦ (∑ i : Fin N,
        Function.update y j t i ^ 2) / 2 from funext fun _ ↦ (Finset.sum_div _ _ _).symm,
      ((hasDerivAt_sum_sq_update y j).div_const 2).deriv]; ring
  have hd2 : ∀ j : Fin N, coordPartial j (coordPartial j H) x = 1 := fun j ↦ by
    rw [hd1 j, coordPartial_eq_deriv_update]; simp [Function.update_self]
  have him := theorem9_phase_schrodinger_complex_potential hC hH hsch
  simp only [hd2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at him
  refine ⟨by rw [him]; ring, fun ⟨r, hr⟩ ↦ ?_⟩
  linarith [show (0 : ℝ) < (N : ℝ) from by exact_mod_cast hN,
    show (V_sch x).im = (N : ℝ) / 2 by rw [him]; ring,
    show (V_sch x).im = 0 from by rw [← hr, Complex.ofReal_im]]

/-- Three-body cyclic rational identity underlying the harmonicity of the Vandermonde polynomial
in the Calogero–Dyson model. -/
theorem calogero_three_body_cyclic_identity {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ((a - b) * (a - c))⁻¹ + ((b - a) * (b - c))⁻¹ + ((c - a) * (c - b))⁻¹ = 0 := by
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc,
    sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm]
  ring

private lemma vandermonde_hasDerivAt_update {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i j : Fin N, i ≠ j → x i ≠ x j) (j : Fin N) (t : ℝ)
    (ht : ∀ k ∈ Finset.univ.erase j, t ≠ x k) :
    let Δ : (Fin N → ℝ) → ℝ :=
      fun y ↦ ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (y p.1 - y p.2)
    HasDerivAt (fun s : ℝ ↦ Δ (Function.update x j s))
      (Δ (Function.update x j t) * ∑ k ∈ Finset.univ.erase j, (t - x k)⁻¹) t := by
  intro Δ
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let u : (Fin N × Fin N) → ℝ → ℝ := fun p s ↦
    Function.update x j s p.1 - Function.update x j s p.2
  let u' : (Fin N × Fin N) → ℝ := fun p ↦ if p.1 = j then 1 else if p.2 = j then -1 else 0
  have hu_hd : ∀ p ∈ S, HasDerivAt (u p) (u' p) t := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : p.1 = j
    · have h2 : p.2 ≠ j := by omega
      simpa [u, u', h1, Function.update_of_ne h2] using (hasDerivAt_id t).sub_const (x p.2)
    · by_cases h2 : p.2 = j
      · simpa [u, u', h1, h2] using (hasDerivAt_id t).const_sub (x p.1)
      · simpa [u, u', h1, h2] using hasDerivAt_const t (x p.1 - x p.2)
  have hu_ne : ∀ p ∈ S, u p t ≠ 0 := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : p.1 = j
    · have h2 : p.2 ≠ j := by omega
      simpa [u, h1, h2, sub_ne_zero] using ht p.2 (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)
    · by_cases h2 : p.2 = j
      · simpa [u, h1, h2, sub_ne_zero] using
          (ht p.1 (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)).symm
      · simpa [u, h1, h2, sub_ne_zero] using hx p.1 p.2 hp.ne
  have hsum_u : ∑ p ∈ S, u' p / u p t = ∑ k ∈ Finset.univ.erase j, (t - x k)⁻¹ := by
    rw [← sum_filter_lt_branch j (fun k ↦ (t - x k)⁻¹)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : p.1 = j
    · have h2 : p.2 ≠ j := by omega
      simp [u, u', h1, Function.update_of_ne h2, one_div]
    · by_cases h2 : p.2 = j
      · simp only [u, u', h1, h2, ↓reduceIte, Function.update_of_ne h1, Function.update_self]
        have hne := sub_ne_zero.mpr (ht p.1 (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩))
        field_simp [hne, sub_ne_zero.mpr (sub_ne_zero.mp hne).symm]; ring
      · simp [u', h1, h2]
  refine (HasDerivAt.fun_finsetProd (u := S) hu_hd).congr_deriv ?_
  rw [show Δ (Function.update x j t) = ∏ q ∈ S, u q t from rfl, ← hsum_u, Finset.mul_sum]
  simp only [smul_eq_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mul_prod_erase S (fun q ↦ u q t) hp]; field_simp [hu_ne p hp]

private lemma sum_triple_rot {N : ℕ} (F : Fin N → Fin N → Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, F j k l =
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, F l j k := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma vandermonde_harmonic_at {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i j : Fin N, i ≠ j → x i ≠ x j) :
    let Δ : (Fin N → ℝ) → ℝ :=
      fun y ↦ ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (y p.1 - y p.2)
    ∑ j : Fin N, coordPartial j (coordPartial j Δ) x = 0 := by
  intro Δ
  have hx_mem : ∀ j : Fin N, x j ∈ {t : ℝ | ∀ k ∈ Finset.univ.erase j, t ≠ x k} := fun j k hk ↦
    hx j k (Finset.mem_erase.mp hk).1.symm
  have hT_open (j : Fin N) : IsOpen {t : ℝ | ∀ k ∈ Finset.univ.erase j, t ≠ x k} := by
    rw [show {t : ℝ | ∀ k ∈ Finset.univ.erase j, t ≠ x k} =
      ⋂ k ∈ Finset.univ.erase j, {t : ℝ | t ≠ x k} by ext; simp]
    exact isOpen_biInter_finset fun _ _ ↦ isOpen_ne
  let g : Fin N → Fin N → Fin N → ℝ := fun j k l ↦
    if j ≠ k ∧ j ≠ l ∧ k ≠ l then ((x j - x k) * (x j - x l))⁻¹ else 0
  have hd2_j : ∀ j : Fin N, coordPartial j (coordPartial j Δ) x =
      Δ x * ∑ k : Fin N, ∑ l : Fin N, g j k l := fun j ↦ by
    let E : Finset (Fin N) := Finset.univ.erase j
    let a : Fin N → ℝ := fun k ↦ (x j - x k)⁻¹
    have hsum_inv : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ E, (t - x k)⁻¹) (-∑ k ∈ E, a k ^ 2) (x j) := by
      rw [← Finset.sum_neg_distrib]; refine HasDerivAt.fun_sum fun k hk ↦ ?_
      simpa [Pi.inv_def, a, neg_div, inv_pow] using
        ((hasDerivAt_id (x j)).sub_const (x k)).inv (sub_ne_zero.mpr (hx_mem j k hk))
    have hd_prod := (vandermonde_hasDerivAt_update hx j (x j) (hx_mem j)).fun_mul hsum_inv
    rw [Function.update_eq_self] at hd_prod
    have hd2 : coordPartial j (coordPartial j Δ) x =
        (Δ x * ∑ k ∈ E, a k) * (∑ k ∈ E, a k) + Δ x * (-∑ k ∈ E, a k ^ 2) := by
      rw [coordPartial_eq_deriv_update]
      exact deriv_eq_of_mem_nhds ((hT_open j).mem_nhds (hx_mem j)) (fun t ht ↦ by
        rw [coordPartial_update_self, (vandermonde_hasDerivAt_update hx j t ht).deriv]) hd_prod
    have hsq_sum : (∑ k ∈ E, a k) * (∑ k ∈ E, a k) - ∑ k ∈ E, a k ^ 2 =
        ∑ k : Fin N, ∑ l : Fin N, g j k l := by
      rw [show E = Finset.univ.filter (· ≠ j) by ext; simp [E], Finset.sum_mul_sum]
      simp_rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · simp [g, hkj]
      · simp only [hkj, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [show a k ^ 2 = ∑ l : Fin N, (if l = k then a k ^ 2 else 0) by simp,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlj : l = j
        · simp [g, hlj, Ne.symm hkj]
        · by_cases hkl : k = l
          · simp [g, hlj, hkl, sq]
          · simp [g, hlj, hkl, Ne.symm hkj, Ne.symm hlj, Ne.symm hkl, a, mul_comm]
    rw [hd2]; linear_combination Δ x * hsq_sum
  have hcyc : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, g j k l = 0 := by
    have hrot1 := sum_triple_rot g
    have hsum0 : ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (g j k l + g k l j + g l j k) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        by_cases h : j ≠ k ∧ j ≠ l ∧ k ≠ l
        · have hc := calogero_three_body_cyclic_identity (hx j k h.1) (hx j l h.2.1)
            (hx k l h.2.2)
          simp only [g, h.1, h.2.1, h.2.2, h.1.symm, h.2.1.symm, h.2.2.symm, ne_eq,
            not_false_eq_true, and_self, ↓reduceIte, mul_comm (x k - x l) (x k - x j)]; exact hc
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
            ite_eq_right_iff.mpr (fun ⟨h1, h2, h3⟩ ↦ absurd ⟨h2.symm, h3.symm, h1⟩ h),
            ite_eq_right_iff.mpr (fun ⟨h1, h2, h3⟩ ↦ absurd ⟨h3, h1.symm, h2.symm⟩ h)]; ring
    simp only [Finset.sum_add_distrib] at hsum0
    linarith [hrot1, hrot1.trans (sum_triple_rot (fun a b c ↦ g c a b)), hsum0]
  simp_rw [hd2_j, ← Finset.mul_sum, hcyc, mul_zero]

/-- Calogero–Dyson $\beta = 2$ ground state: the Vandermonde–Gaussian wave function
$\Psi(x) = \bigl(\prod_{i < j} (x_i - x_j)\bigr) \exp(-\frac{1}{2} \sum_i x_i^2)$ is an
exact eigenfunction of $-\frac{1}{2}\Delta + \frac{1}{2}\sum_i x_i^2$ with eigenvalue $N^2 / 2$
on the locus of distinct coordinates. -/
theorem dyson_beta2_vandermonde_harmonic_eigenfunction (N : ℕ) {x : Fin N → ℝ}
    (hx : ∀ i j : Fin N, i ≠ j → x i ≠ x j) :
    let Ψ : (Fin N → ℝ) → ℝ := fun y ↦
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (y p.1 - y p.2)) *
        Real.exp (-(∑ i : Fin N, y i ^ 2) / 2);
    -(1 / 2 : ℝ) * ∑ j : Fin N, coordPartial j (coordPartial j Ψ) x +
        (1 / 2 : ℝ) * (∑ i : Fin N, x i ^ 2) * Ψ x =
      ((N : ℝ) ^ 2 / 2) * Ψ x := by
  intro Ψ
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let Δ : (Fin N → ℝ) → ℝ := fun y ↦ ∏ p ∈ S, (y p.1 - y p.2)
  let G : (Fin N → ℝ) → ℝ := fun y ↦ Real.exp (-(∑ i : Fin N, y i ^ 2) / 2)
  have hΔ_cd : ContDiff ℝ 2 Δ := contDiff_prod fun p _ ↦
    (contDiff_apply ℝ (fun _ ↦ ℝ) p.1).sub (contDiff_apply ℝ (fun _ ↦ ℝ) p.2)
  have hG_cd : ContDiff ℝ 2 G := Real.contDiff_exp.comp
    (((ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) i).pow 2).neg).div_const 2)
  have hdΔ_x (j : Fin N) :
      coordPartial j Δ x = Δ x * ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ := by
    rw [coordPartial_eq_deriv_update]; simpa [Function.update_eq_self] using
      (vandermonde_hasDerivAt_update hx j (x j) fun k hk ↦
        hx j k (Finset.mem_erase.mp hk).1.symm).deriv
  have hdG (j : Fin N) (y : Fin N → ℝ) : coordPartial j G y = -y j * G y := by
    rw [coordPartial_eq_deriv_update,
      ((hasDerivAt_sum_sq_update y j).fun_neg.div_const 2).exp.deriv]
    simp only [Function.update_eq_self]; dsimp only [G]; ring
  have hd2G (j : Fin N) : coordPartial j (coordPartial j G) x = (x j ^ 2 - 1) * G x := by
    have hd_y : HasDerivAt (fun t : ℝ ↦ -(Function.update x j t j)) (-1) (x j) :=
      (hasDerivAt_id (x j)).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hd_G := hasDerivAt_update_coordPartial j (hG_cd.differentiable two_ne_zero x)
    rw [show coordPartial j G = fun y ↦ -y j * G y from funext (hdG j),
      coordPartial_eq_deriv_update, (hd_y.fun_mul hd_G).deriv,
      Function.update_self, Function.update_eq_self, hdG j x]; ring
  have hcross_sum : ∑ j : Fin N, x j * coordPartial j Δ x =
      ((N : ℝ) * ((N : ℝ) - 1) / 2) * Δ x := by
    let g₂ : Fin N → Fin N → ℝ := fun j k ↦ if j ≠ k then x j * (x j - x k)⁻¹ else 0
    have hsplit :
        ∑ j : Fin N, x j * coordPartial j Δ x = Δ x * ∑ j : Fin N, ∑ k : Fin N, g₂ j k := by
      simp_rw [hdΔ_x]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (x j) (Δ x), mul_assoc, Finset.mul_sum]; congr 1
      rw [← Finset.sum_filter, show Finset.univ.filter (fun k : Fin N ↦ j ≠ k) =
        Finset.univ.erase j by ext k; simp [ne_comm]]
    have h2 : 2 * ∑ j : Fin N, ∑ k : Fin N, g₂ j k = (N : ℝ) * ((N : ℝ) - 1) := by
      have hpair (j k : Fin N) : g₂ j k + g₂ k j = if j ≠ k then (1 : ℝ) else 0 := by
        by_cases hjk : j = k
        · simp [g₂, hjk]
        · simp only [g₂, hjk, ne_eq, not_false_eq_true, ↓reduceIte, Ne.symm hjk]
          field_simp [sub_ne_zero.mpr (hx j k hjk), sub_ne_zero.mpr (hx j k hjk).symm]; ring
      have hdiag (j : Fin N) : ∑ k : Fin N, (g₂ j k + g₂ k j) = (N : ℝ) - 1 := by
        simp_rw [hpair, ← Finset.sum_filter, show Finset.univ.filter (fun k : Fin N ↦ j ≠ k) =
            Finset.univ.erase j by ext; simp [ne_comm], Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (Fin.pos j), Nat.cast_one]
      linarith [show ∑ j : Fin N, ∑ k : Fin N, (g₂ j k + g₂ k j) = (N : ℝ) * ((N : ℝ) - 1) by
          simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
        show 2 * ∑ j, ∑ k, g₂ j k = ∑ j, ∑ k, (g₂ j k + g₂ k j) by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_comm (f := fun j k ↦ g₂ j k)]; ring]
    rw [hsplit]; linear_combination (Δ x / 2) * h2
  have hΨ_prod (j : Fin N) : coordPartial j (coordPartial j Ψ) x =
      coordPartial j (coordPartial j Δ) x * G x + 2 * coordPartial j Δ x * coordPartial j G x +
        Δ x * coordPartial j (coordPartial j G) x := by
    have hd_at (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (y : Fin N → ℝ) :=
      coordPartial_differentiableAt_update j (hF.differentiable two_ne_zero y)
    have hd_cd (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) :=
      coordPartial_differentiableAt_update j
        ((contDiff_one_coordPartial j hF).differentiable one_ne_zero x)
    have hdΨ : coordPartial j Ψ = fun y ↦ coordPartial j Δ y * G y + Δ y * coordPartial j G y :=
      funext fun y ↦ coordPartial_mul_at j (hd_at Δ hΔ_cd y) (hd_at G hG_cd y)
    rw [show Ψ = fun y ↦ Δ y * G y from rfl, hdΨ,
      coordPartial_add_at j ((hd_cd Δ hΔ_cd).mul (hd_at G hG_cd x))
        ((hd_at Δ hΔ_cd x).mul (hd_cd G hG_cd)),
      coordPartial_mul_at j (hd_cd Δ hΔ_cd) (hd_at G hG_cd x),
      coordPartial_mul_at j (hd_at Δ hΔ_cd x) (hd_cd G hG_cd)]; ring
  have hΔG_sum : ∑ j : Fin N, coordPartial j (coordPartial j Ψ) x =
      ((∑ i : Fin N, x i ^ 2) - (N : ℝ) ^ 2) * Ψ x := by
    have hΔ0 : ∑ j : Fin N, coordPartial j (coordPartial j Δ) x = 0 := vandermonde_harmonic_at hx
    simp_rw [hΨ_prod, Finset.sum_add_distrib, ← Finset.sum_mul, hΔ0, zero_mul, zero_add]
    rw [show ∑ j : Fin N, 2 * coordPartial j Δ x * coordPartial j G x =
        -((N : ℝ) * ((N : ℝ) - 1)) * Ψ x by
      simp_rw [hdG _ x, show ∀ j : Fin N, 2 * coordPartial j Δ x * (-x j * G x) =
        (-2 * G x) * (x j * coordPartial j Δ x) from fun _ ↦ by ring,
        ← Finset.mul_sum, hcross_sum]; dsimp only [Ψ, Δ, G]; ring,
      show ∑ j : Fin N, Δ x * coordPartial j (coordPartial j G) x =
        ((∑ i : Fin N, x i ^ 2) - (N : ℝ)) * Ψ x by
      simp_rw [hd2G, show ∀ j : Fin N, Δ x * ((x j ^ 2 - 1) * G x) = Ψ x * (x j ^ 2 - 1) from
        fun _ ↦ by dsimp only [Ψ, Δ, G]; ring, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring]
    ring
  rw [hΔG_sum]; ring

/-! ### 5. GUE Density Refutations and Hermite Slater-Determinant Bridge -/

/-- For `N = n + 1 \ge 2` and `c \ne 0`, the GUE Vandermonde joint eigenvalue density cannot
equal any single-particle sum `\sum_i \|\psi(x_i)\|^2`. -/
theorem theorem10_sum_formula_refuted {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0)
    (ψ : ℝ → ℂ) :
    ¬ ∀ x : Fin (n + 1) → ℝ,
      gueVandermondeDensity c x = ∑ i : Fin (n + 1), ‖ψ (x i)‖ ^ 2 := by
  intro h
  have hlt01 : (0 : Fin (n + 1)) < 1 := by
    simp [Fin.lt_def, Nat.one_mod_eq_one.mpr (by omega : n + 1 ≠ 1)]
  have hψ_zero : ∀ a : ℝ, ‖ψ a‖ ^ 2 = 0 := fun a ↦ by
    have ha := h (fun _ ↦ a)
    rw [gueVandermondeDensity_apply, Finset.prod_eq_zero (Finset.mem_filter.mpr
      ⟨Finset.mem_univ ((0 : Fin (n + 1)), (1 : Fin (n + 1))), hlt01⟩) (by simp), mul_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (by exact_mod_cast (Nat.succ_pos n).ne')
  let x₀ : Fin (n + 1) → ℝ := fun i ↦ (i : ℝ)
  have hx₀ := h x₀
  simp_rw [hψ_zero, Finset.sum_const_zero] at hx₀; rw [gueVandermondeDensity_apply] at hx₀
  exact mul_ne_zero (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (Real.exp_pos _).ne'))
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero 2 (abs_ne_zero.mpr (sub_ne_zero.mpr
      (Nat.cast_injective.ne (Fin.lt_def.mp (Finset.mem_filter.mp hp).2).ne)))) hx₀

/-- The literal product `0 \le i \le j \le n` vanishes identically for all `n`, `c`, and `X`
because of the diagonal factors `|X_i - X_i|^2 = 0`. -/
theorem equation_opi_identically_zero (n : ℕ) (c : ℝ) (X : Fin (n + 1) → ℝ) :
    literalOpiProduct n c X = 0 := by
  rw [literalOpiProduct_apply, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1)))
    (Finset.prod_eq_zero (Finset.mem_Ici.mpr (Fin.zero_le 0)) (by simp)), mul_zero]

/-- Determinant evaluation at `n = 1` of the literal matrix `![![1, 1], ![1, 2 * x₁]]`, yielding
`2 * x₁ - 1 \ne 2 * x₁` for every `x₁ : ℝ`. -/
theorem equation_hor1_det_refuted (x₁ : ℝ) :
    Matrix.det ![![(1 : ℝ), 1], ![1, 2 * x₁]] = 2 * x₁ - 1 ∧
      Matrix.det ![![(1 : ℝ), 1], ![1, 2 * x₁]] ≠ 2 * x₁ := by
  have hdet : Matrix.det ![![(1 : ℝ), 1], ![1, 2 * x₁]] = 2 * x₁ - 1 := by
    simpa using Matrix.det_fin_two (![![(1 : ℝ), 1], ![1, 2 * x₁]] : Matrix (Fin 2) (Fin 2) ℝ)
  exact ⟨hdet, by rw [hdet]; linarith⟩

/-- Repaired Hermite Slater-determinant / Vandermonde identity (`\label{hor1}`, with column `0`
corrected from repeated `H_0(x_0)` to `H_i(x_0)`): for every `N : ℕ` and `x : Fin N → ℝ`,
the determinant of `(H_i(x_j))_{0 ≤ i, j < N}` equals `2 ^ (N.choose 2)` times the
Vandermonde product `∏ i < j, (x j - x i)`. -/
theorem hermite_vandermonde_det_eq (N : ℕ) (x : Fin N → ℝ) :
    (Matrix.of (fun i j : Fin N ↦ (Polynomial.physicistsHermiteR i.val).eval (x j))).det =
      (2 : ℝ) ^ (N.choose 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let p : Fin N → Polynomial ℝ := fun i ↦
    Polynomial.C (((2 : ℝ) ^ i.val)⁻¹) * Polynomial.physicistsHermiteR i.val
  have hp_deg : ∀ i : Fin N, (p i).natDegree = i.val := fun i ↦ by
    have hne : ((2 : ℝ) ^ i.val)⁻¹ ≠ 0 := by positivity
    rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_physicistsHermiteR]
  have hp_monic : ∀ i : Fin N, (p i).Monic := fun i ↦ by
    change (p i).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by positivity)),
      Polynomial.leadingCoeff_physicistsHermiteR, inv_mul_cancel₀ (by positivity)]
  have hcol : Matrix.of (fun i j : Fin N ↦ (Polynomial.physicistsHermiteR i.val).eval (x j)) =
      Matrix.of (fun i j : Fin N ↦ (2 : ℝ) ^ i.val * (p i).eval (x j)) := by
    ext i j
    simp only [Matrix.of_apply, p, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp
  have hpow : (∏ i : Fin N, (2 : ℝ) ^ i.val) = (2 : ℝ) ^ (N.choose 2) := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k),
      Finset.sum_range_id, Nat.choose_two_right]
  have hdet_col := Matrix.det_mul_column (fun i : Fin N ↦ (2 : ℝ) ^ i.val)
    (Matrix.of (fun i j : Fin N ↦ (p i).eval (x j)))
  simp only [Matrix.of_apply] at hdet_col
  rw [hcol, hdet_col, hpow,
    ← Matrix.det_transpose (Matrix.of (fun i j : Fin N ↦ (p i).eval (x j))),
    show Matrix.transpose (Matrix.of (fun i j : Fin N ↦ (p i).eval (x j))) =
      Matrix.of (fun i j : Fin N ↦ (p j).eval (x i)) by rfl,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x p hp_deg hp_monic,
    Matrix.det_vandermonde]

/-- Repaired Section 6 GUE probability density (`\label{opi}`, with `0 ≤ i < j ≤ n` and
`-∑ i, X i ^ 2`): equals `gueVandermondeDensity C X` for all `n : ℕ`, `C : ℝ`, and
`X : Fin (n + 1) → ℝ`. -/
theorem repaired_opi_product_eq_gueVandermondeDensity (n : ℕ) (C : ℝ) (X : Fin (n + 1) → ℝ) :
    C * Real.exp (-(∑ i : Fin (n + 1), X i ^ 2)) *
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |X i - X j| ^ 2) =
      gueVandermondeDensity C X := by
  have hexp : Real.exp (-(∑ i : Fin (n + 1), X i ^ 2)) =
      ∏ i : Fin (n + 1), Real.exp (-(X i ^ 2)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hprod : ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |X i - X j| ^ 2 =
      ∏ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
        |X p.1 - X p.2| ^ 2 := by
    calc
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |X i - X j| ^ 2
          = ∏ s ∈ (Finset.univ : Finset (Fin (n + 1))).sigma fun i ↦ Finset.Ioi i,
              |X s.1 - X s.2| ^ 2 := by
        rw [Finset.prod_sigma']
      _ = ∏ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2),
            |X p.1 - X p.2| ^ 2 := by
        refine Finset.prod_bij (fun s _ ↦ (s.1, s.2)) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs
          simp [Finset.mem_filter, hs]
        · intro a _ b _ hab
          cases a; cases b; simp_all
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p.1, p.2⟩, by simp [Finset.mem_sigma, Finset.mem_Ioi, hp], rfl⟩
        · intro _ _; rfl
  rw [gueVandermondeDensity_apply, hexp, hprod]

/-- Connecting repaired `\label{hor1}` and `\label{opi}`: squaring the `(n + 1)`-particle
Gaussian-weighted Hermite Slater determinant equals `gueVandermondeDensity`. -/
theorem hermite_slater_det_sq_eq_gueVandermondeDensity (n : ℕ) (c : ℝ) (X : Fin (n + 1) → ℝ) :
    (c * Real.exp (-(∑ i : Fin (n + 1), X i ^ 2) / 2) *
        (Matrix.of (fun i j : Fin (n + 1) ↦
          (Polynomial.physicistsHermiteR i.val).eval (X j))).det) ^ 2 =
      gueVandermondeDensity (c ^ 2 * (2 : ℝ) ^ (2 * (n + 1).choose 2)) X := by
  rw [hermite_vandermonde_det_eq, ← repaired_opi_product_eq_gueVandermondeDensity]
  have hexp : (Real.exp (-(∑ i : Fin (n + 1), X i ^ 2) / 2)) ^ 2 =
      Real.exp (-(∑ i : Fin (n + 1), X i ^ 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsq : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (X j - X i)) ^ 2 =
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |X i - X j| ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← sq_abs (X j - X i), abs_sub_comm]
  rw [mul_pow, mul_pow, mul_pow, hexp, hsq, ← pow_mul, mul_comm ((n + 1).choose 2) 2]
  ring

/-- Exact identification of the Hermite Slater-determinantal probability density
`ProbabilityTheory.detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)` with
`gueVandermondeDensity`. -/
theorem gueDensity_eq_slaterDet_hermite (N : ℕ) (x : Fin N → ℝ) :
    ProbabilityTheory.detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x =
      (N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
        gueVandermondeDensity
          (ProbabilityTheory.gueUnscaledNormConst N * (2 : ℝ) ^ (N.choose 2)) x := by
  rw [ProbabilityTheory.detDensity_hermiteFunction_eq,
    gueUnscaledOrderedDensity_sqrt_two_mul_eq_gueVandermondeDensity]
end Papers.arxiv_2107_06494
