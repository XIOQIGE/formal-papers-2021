module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. N. Dubinin, "Some remarks on rotation
   theorems for complex polynomials", arXiv:2102.01376, https://arxiv.org/abs/2102.01376.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
public import PaperLib.Analysis.Polynomial.BernsteinLax
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Complex.Polynomial.Basic

import PaperLib.Analysis.Complex.BoundarySchwarz.Boundary
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Preliminaries, Section 1 Bounds, and Polynomial–Blaschke Bridge

This module establishes the analytic and algebraic preliminaries for V. N. Dubinin's rotation
theorems for complex polynomials (`arXiv:2102.01376`):

1. **Rotation speed and normalized rotation functional**: `rotSpeed`, its identification with the
   angular derivative $(\arg P(e^{i\theta}))'_\theta$, the normalized functional `lambdaRot`, and
   rotational normalization `tildePoly`.
2. **Section 1 rotation inequalities**: the classical lower bound $\mathrm{Re}(z P'(z)/P(z)) \ge
   n / 2$ with its exact unit-circle equality characterization, Vieta's coefficient inequality
   $|c_0| \le |c_n|$, Dubinin's coefficient-sharpened lower bound, the exterior upper bound for
   polynomials with all roots in $\{|z| \ge 1\}$, and comparison with the earlier $\sqrt{|c_n|}$
   bound.
3. **Blaschke–polynomial bridge**: decomposition of roots of a polynomial with zeros in the closed
   unit disk into `interiorRoots` and `boundaryRoots`, construction of the associated finite
   Blaschke products `polyBlaschke` and `polyBlaschkeFixedOne`, Schwarz-class membership of
   $z \mapsto z B(z)$, unit-circle logarithmic derivative identities expressing boundary derivatives
   in terms of `lambdaRot`, and origin Taylor coefficients `f'(0)` and `f''(0)/2`.

## Main declarations

- `Papers.arxiv_2102_01376.rotSpeed`, `Papers.arxiv_2102_01376.hasDerivAt_arg_eval_exp`,
  `Papers.arxiv_2102_01376.lambdaRot`, `Papers.arxiv_2102_01376.tildePoly`.
- `Papers.arxiv_2102_01376.re_mul_derivative_div_ge_half_deg`,
  `Papers.arxiv_2102_01376.rotSpeed_ge_half_deg`,
  `Papers.arxiv_2102_01376.rotSpeed_eq_half_deg_iff_forall_root_norm_eq_one`,
  `Papers.arxiv_2102_01376.norm_coeff_zero_le_norm_coeff_natDegree`,
  `Papers.arxiv_2102_01376.rotSpeed_ge_half_deg_add_coeff_ratio`,
  `Papers.arxiv_2102_01376.rotSpeed_le_half_deg_add_coeff_ratio_of_roots_ge_one`,
  `Papers.arxiv_2102_01376.weakened_coeff_ratio_le_coeff_ratio`.
- `Papers.arxiv_2102_01376.interiorRoots`, `Papers.arxiv_2102_01376.boundaryRoots`,
  `Papers.arxiv_2102_01376.polyBlaschke`, `Papers.arxiv_2102_01376.polyBlaschkeFixedOne`,
  `Papers.arxiv_2102_01376.isSchwarzMap_mul_polyBlaschke`,
  `Papers.arxiv_2102_01376.norm_deriv_mul_polyBlaschke_eq_lambdaRot_add_one`,
  `Papers.arxiv_2102_01376.iteratedDeriv_two_mul_polyBlaschke_zero_div_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.01376v1`):
- Section 1 (`Introduction`): `rotSpeed`, `hasDerivAt_arg_eval_exp`, `rotSpeed_ge_half_deg`,
  `rotSpeed_eq_half_deg_iff_forall_root_norm_eq_one`, `rotSpeed_ge_half_deg_add_coeff_ratio`,
  `rotSpeed_le_half_deg_add_coeff_ratio_of_roots_ge_one`, `weakened_coeff_ratio_le_coeff_ratio`.
- Section 2 (`Rotation theorems`, Blaschke setup): `lambdaRot`, `tildePoly`, `polyBlaschke`,
  `polyBlaschkeFixedOne`, `norm_deriv_mul_polyBlaschke_eq_lambdaRot_add_one`,
  `norm_deriv_polyBlaschkeFixedOne_eq_lambdaRot`, `deriv_mul_polyBlaschke_zero`,
  `iteratedDeriv_two_mul_polyBlaschke_zero_div_two`, `deriv_mul_polyBlaschkeFixedOne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_01376

open Complex Metric Polynomial Set
open PaperLib
open scoped ComplexConjugate Polynomial Topology

/-! ### Rotation speed, normalized functional $\Lambda(P, z)$, and $\tilde{P}$ -/

/-- The angular rotation speed $\mathrm{Re}\bigl(z P'(z) / P(z)\bigr)$ of a complex polynomial $P$
at $z \in \mathbb{C}$. -/
noncomputable def rotSpeed (p : ℂ[X]) (z : ℂ) : ℝ :=
  (z * p.derivative.eval z / p.eval z).re

/-- Definitional unfolding of `rotSpeed`. -/
theorem rotSpeed_def (p : ℂ[X]) (z : ℂ) :
    rotSpeed p z = (z * p.derivative.eval z / p.eval z).re := rfl

/-- Evaluation formula for `rotSpeed`. -/
theorem rotSpeed_apply (p : ℂ[X]) (z : ℂ) :
    rotSpeed p z = (z * p.derivative.eval z / p.eval z).re := rfl

/-- At any point $z_0 \in \mathbb{C}$ where $P(z_0) \ne 0$, the angular derivative
$\left.\frac{d}{d\theta}\right|_{\theta=0} \arg\bigl(P(z_0 e^{i\theta}) / P(z_0)\bigr)$ equals
`rotSpeed p z₀`. -/
theorem hasDerivAt_arg_eval_exp {p : ℂ[X]} {z₀ : ℂ} (hpz : p.eval z₀ ≠ 0) :
    HasDerivAt
      (fun θ : ℝ ↦ (p.eval (z₀ * Complex.exp ((θ : ℂ) * Complex.I)) / p.eval z₀).arg)
      (rotSpeed p z₀) 0 := by
  let γ : ℝ → ℂ := fun θ ↦ z₀ * Complex.exp ((θ : ℂ) * Complex.I)
  have hθ : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
  have hγ : HasDerivAt γ (z₀ * Complex.I) 0 := by
    have h := hθ.cexp.const_mul z₀
    simpa [γ] using h
  have hpγ : HasDerivAt (fun θ : ℝ ↦ p.eval (γ θ))
      ((z₀ * Complex.I) * p.derivative.eval z₀) 0 := by
    have hcomp := (p.hasDerivAt z₀).scomp_of_eq 0 hγ (by simp [γ])
    simpa [Function.comp_def, smul_eq_mul] using hcomp
  let φ : ℝ → ℂ := fun θ ↦ p.eval (γ θ) / p.eval z₀
  have hφ : HasDerivAt φ (((z₀ * Complex.I) * p.derivative.eval z₀) / p.eval z₀) 0 :=
    hpγ.div_const (p.eval z₀)
  have hφ0 : φ 0 = 1 := by simp [φ, γ, hpz]
  have hlog : HasDerivAt (fun θ : ℝ ↦ Complex.log (φ θ))
      ((((z₀ * Complex.I) * p.derivative.eval z₀) / p.eval z₀) / φ 0) 0 :=
    hφ.clog_real (by rw [hφ0]; exact Or.inl one_pos)
  have him : HasDerivAt (fun θ : ℝ ↦ (Complex.log (φ θ)).im)
      (((((z₀ * Complex.I) * p.derivative.eval z₀) / p.eval z₀) / φ 0).im) 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hlog
  have hval : ((((z₀ * Complex.I) * p.derivative.eval z₀) / p.eval z₀) / φ 0).im =
      rotSpeed p z₀ := by
    rw [hφ0, div_one, show (z₀ * Complex.I) * p.derivative.eval z₀ / p.eval z₀ =
      (z₀ * p.derivative.eval z₀ / p.eval z₀) * Complex.I by ring]
    simp [rotSpeed_def]
  rw [hval] at him
  refine him.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp [φ, γ, Complex.log_im]

/-- The normalized rotation functional $\Lambda(P, z) := 2\,\mathrm{rotSpeed}(P, z) - n$. -/
noncomputable def lambdaRot (p : ℂ[X]) (n : ℕ) (z : ℂ) : ℝ :=
  2 * rotSpeed p z - (n : ℝ)

/-- Definitional unfolding of `lambdaRot`. -/
theorem lambdaRot_def (p : ℂ[X]) (n : ℕ) (z : ℂ) :
    lambdaRot p n z = 2 * rotSpeed p z - (n : ℝ) := rfl

/-- Evaluation formula for `lambdaRot`. -/
theorem lambdaRot_apply (p : ℂ[X]) (n : ℕ) (z : ℂ) :
    lambdaRot p n z = 2 * rotSpeed p z - (n : ℝ) := rfl

/-- The rotated polynomial $\tilde{P}(z) := P(z_0 z)$. -/
noncomputable def tildePoly (p : ℂ[X]) (z₀ : ℂ) : ℂ[X] :=
  p.comp (Polynomial.C z₀ * Polynomial.X)

/-- Definitional unfolding of `tildePoly`. -/
theorem tildePoly_def (p : ℂ[X]) (z₀ : ℂ) :
    tildePoly p z₀ = p.comp (Polynomial.C z₀ * Polynomial.X) := rfl

/-- Evaluation formula for `tildePoly`. -/
@[simp, grind =]
theorem tildePoly_eval (p : ℂ[X]) (z₀ z : ℂ) :
    (tildePoly p z₀).eval z = p.eval (z₀ * z) := by
  simp [tildePoly]

/-- Coefficient formula for `tildePoly`. -/
@[simp, grind =]
theorem tildePoly_coeff (p : ℂ[X]) (z₀ : ℂ) (k : ℕ) :
    (tildePoly p z₀).coeff k = p.coeff k * z₀ ^ k := by
  rw [tildePoly_def]
  induction p using Polynomial.induction_on' generalizing k with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; ring
    · simp

/-- Rotation by a nonzero scalar preserves `natDegree`. -/
theorem tildePoly_natDegree {p : ℂ[X]} {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (tildePoly p z₀).natDegree = p.natDegree := by
  rw [tildePoly_def, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X z₀ hz₀, mul_one]

/-- Rotation by a nonzero scalar preserves nonzeroness. -/
theorem tildePoly_ne_zero {p : ℂ[X]} {z₀ : ℂ} (hp : p ≠ 0) (hz₀ : z₀ ≠ 0) :
    tildePoly p z₀ ≠ 0 := by
  intro h0
  have hdeg : (tildePoly p z₀).coeff p.natDegree = 0 := by simp [h0]
  rw [tildePoly_coeff, mul_eq_zero] at hdeg
  exact hdeg.elim (Polynomial.leadingCoeff_ne_zero.mpr hp) (pow_ne_zero p.natDegree hz₀)

/-- If $\|z_0\| = 1$ and every root of $P$ lies in $\{\|w\| \le 1\}$, then every root of
$\tilde{P}(z) = P(z_0 z)$ also lies in $\{\|w\| \le 1\}$. -/
theorem tildePoly_roots_norm_le_one {p : ℂ[X]} {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    ∀ β ∈ (tildePoly p z₀).roots, ‖β‖ ≤ 1 := by
  by_cases hp0 : p = 0
  · intro β hβ; simp [hp0, tildePoly_def] at hβ
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
  intro β hβ
  have hev : p.eval (z₀ * β) = 0 := by
    simpa [tildePoly_eval] using (Polynomial.mem_roots (tildePoly_ne_zero hp0 hz₀_ne)).mp hβ
  have hle := hroots (z₀ * β) ((Polynomial.mem_roots hp0).mpr hev)
  rwa [norm_mul, hz₀, one_mul] at hle

/-- Invariance of `rotSpeed` under `tildePoly`. -/
@[simp]
theorem rotSpeed_tildePoly (p : ℂ[X]) (z₀ z : ℂ) :
    rotSpeed (tildePoly p z₀) z = rotSpeed p (z₀ * z) := by
  have hderiv : (tildePoly p z₀).derivative =
      p.derivative.comp (Polynomial.C z₀ * Polynomial.X) * Polynomial.C z₀ := by
    rw [tildePoly_def, Polynomial.derivative_comp, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add, mul_one, mul_comm]
  rw [rotSpeed_def, rotSpeed_def, hderiv, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, tildePoly_eval]
  congr 1; ring

/-- Invariance of `lambdaRot` under `tildePoly`. -/
@[simp]
theorem lambdaRot_tildePoly (p : ℂ[X]) (n : ℕ) (z₀ z : ℂ) :
    lambdaRot (tildePoly p z₀) n z = lambdaRot p n (z₀ * z) := by
  rw [lambdaRot_def, lambdaRot_def, rotSpeed_tildePoly]

/-! ### Section 1 rotation bounds and coefficient inequalities -/

private lemma re_div_sub_eq_half_add {z α : ℂ} (hz : ‖z‖ = 1) (hza : z ≠ α) :
    (z / (z - α)).re = 1 / 2 + (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2) := by
  have hsub_ne : z - α ≠ 0 := sub_ne_zero.mpr hza
  have hnorm_pos : 0 < ‖z - α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
  have hdiv : z / (z - α) = z * conj (z - α) / ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
    have hden : (z - α) * conj (z - α) = ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj_ne : conj (z - α) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hsub_ne
    rw [← hden, mul_div_mul_right _ _ hconj_ne]
  have hre : (z / (z - α)).re = (z * conj (z - α)).re / ‖z - α‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_re]
  have hnum : (z * conj (z - α)).re = 1 - (z * conj α).re := by
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow]
    simp
  have hden : ‖z - α‖ ^ 2 = 1 - 2 * (z * conj α).re + ‖α‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq z, hz, one_pow,
      Complex.normSq_eq_norm_sq α]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  field_simp [hnorm_pos.ne']
  linarith

private lemma rotSpeed_sub_half_deg_eq_sum {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    rotSpeed p z - (n : ℝ) / 2 =
      (p.roots.map fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum := by
  have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz
  have hmul : z * p.derivative.eval z / p.eval z = (p.roots.map fun α ↦ z / (z - α)).sum := by
    rw [mul_div_assoc, hlog, ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by ring)
  have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hcard : (p.roots.card : ℝ) = n := by
    exact_mod_cast (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hp_deg
  have hsplit : p.roots.map (fun α ↦ (z / (z - α)).re) =
      p.roots.map (fun α ↦ (1 / 2 : ℝ) + (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)) := by
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hza : z ≠ α := fun h ↦ hpz (h ▸ (Polynomial.mem_roots hp0).mp hα)
    exact re_div_sub_eq_half_add hz hza
  have hsum_add :
      (p.roots.map fun α ↦ (1 / 2 : ℝ) + (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum =
        (p.roots.map fun _ : ℂ ↦ (1 / 2 : ℝ)).sum +
          (p.roots.map fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum := by
    clear hsplit hmul hlog
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons, ih]
      ring
  rw [rotSpeed_def, hmul, hre_sum, Multiset.map_map]
  simp only [Function.comp_def] at *
  rw [hsplit, hsum_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
  ring

private lemma eq_zero_of_mem_of_sum_eq_zero {s : Multiset ℝ} (hnn : ∀ x ∈ s, 0 ≤ x)
    (hsum : s.sum = 0) {x : ℝ} (hx : x ∈ s) : x = 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.sum_cons] at hsum
  have ht : 0 ≤ t.sum := Multiset.sum_nonneg fun y hy ↦ hnn y (Multiset.mem_cons_of_mem hy)
  have hx0 : 0 ≤ x := hnn x (Multiset.mem_cons_self x t)
  linarith

/-- Classical unit-circle rotation lower bound: if all roots of $P \ne 0$ of degree $n$ lie in
$\{\|w\| \le 1\}$, then $\mathrm{Re}(z P'(z) / P(z)) \ge n / 2$ wherever $\|z\| = 1$ and
$P(z) \ne 0$. -/
theorem re_mul_derivative_div_ge_half_deg {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hpz : p.eval z ≠ 0) :
    (n : ℝ) / 2 ≤ (z * p.derivative.eval z / p.eval z).re := by
  have hdiff := rotSpeed_sub_half_deg_eq_sum hp_deg hp0 hz hpz
  have hnonneg : 0 ≤ (p.roots.map fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum := by
    refine Multiset.sum_nonneg fun x hx ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    have hα_le : ‖α‖ ≤ 1 := hroots α hα
    have hnum : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
    exact div_nonneg hnum (by positivity)
  rw [rotSpeed_def] at hdiff
  linarith

/-- Classical unit-circle rotation lower bound in terms of `rotSpeed`. -/
theorem rotSpeed_ge_half_deg {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    (n : ℝ) / 2 ≤ rotSpeed p z :=
  re_mul_derivative_div_ge_half_deg hp_deg hp0 hroots hz hpz

/-- Nonnegativity of $\Lambda(P, z)$ on the unit circle away from roots of $P$. -/
theorem lambdaRot_nonneg {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    0 ≤ lambdaRot p n z := by
  have h := rotSpeed_ge_half_deg hp_deg hp0 hroots hz hpz
  rw [lambdaRot_def]
  linarith

/-- Equality characterization in the classical rotation bound: for $P \ne 0$ with all roots in
$\{\|w\| \le 1\}$, `rotSpeed p z = n / 2` if and only if every root of $P$ lies on the unit
circle. -/
theorem rotSpeed_eq_half_deg_iff_forall_root_norm_eq_one {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    rotSpeed p z = (n : ℝ) / 2 ↔ ∀ α ∈ p.roots, ‖α‖ = 1 := by
  have hdiff := rotSpeed_sub_half_deg_eq_sum hp_deg hp0 hz hpz
  constructor
  · intro heq α hα
    have hsum0 : (p.roots.map fun β ↦ (1 - ‖β‖ ^ 2) / (2 * ‖z - β‖ ^ 2)).sum = 0 := by
      linarith
    have hnonneg : ∀ x ∈ p.roots.map (fun β ↦ (1 - ‖β‖ ^ 2) / (2 * ‖z - β‖ ^ 2)), 0 ≤ x := by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
      have hβ_le : ‖β‖ ≤ 1 := hroots β hβ
      exact div_nonneg (by nlinarith [norm_nonneg β]) (by positivity)
    have hmem : (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2) ∈
        p.roots.map (fun β ↦ (1 - ‖β‖ ^ 2) / (2 * ‖z - β‖ ^ 2)) :=
      Multiset.mem_map.mpr ⟨α, hα, rfl⟩
    have hterm0 : (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2) = 0 :=
      eq_zero_of_mem_of_sum_eq_zero hnonneg hsum0 hmem
    have hza : z - α ≠ 0 := sub_ne_zero.mpr fun h ↦ hpz (h ▸ (Polynomial.mem_roots hp0).mp hα)
    have hden_ne : (2 * ‖z - α‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at hterm0
    have h1 : 1 - ‖α‖ ^ 2 = 0 := hterm0.resolve_right hden_ne
    nlinarith [norm_nonneg α]
  · intro heq
    have hmap0 : p.roots.map (fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)) =
        p.roots.map (fun _ ↦ (0 : ℝ)) := by
      refine Multiset.map_congr rfl fun α hα ↦ ?_
      rw [heq α hα]
      simp
    rw [hmap0, Multiset.map_const', Multiset.sum_replicate, smul_zero] at hdiff
    linarith

/-- Characterization of $\Lambda(P, z) = 0$ on the unit circle. -/
theorem lambdaRot_eq_zero_iff_forall_root_norm_eq_one {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    lambdaRot p n z = 0 ↔ ∀ α ∈ p.roots, ‖α‖ = 1 := by
  rw [lambdaRot_def, sub_eq_zero, ← rotSpeed_eq_half_deg_iff_forall_root_norm_eq_one hp_deg hp0
    hroots hz hpz]
  constructor <;> intro h <;> linarith

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_le_one {s : Multiset ℝ} (h0 : ∀ x ∈ s, 0 ≤ x)
    (h1 : ∀ x ∈ s, x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have hs_nn : 0 ≤ s.prod :=
      Multiset.prod_nonneg fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx)
    have hs_le : s.prod ≤ 1 :=
      ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx))
    calc
      a * s.prod ≤ 1 * s.prod :=
        mul_le_mul_of_nonneg_right (h1 a (Multiset.mem_cons_self a s)) hs_nn
      _ = s.prod := one_mul _
      _ ≤ 1 := hs_le

private lemma norm_coeff_zero_eq_norm_coeff_natDegree_mul_prod {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) :
    ‖p.coeff 0‖ = ‖p.coeff n‖ * (p.roots.map norm).prod := by
  have hvieta := (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [Polynomial.leadingCoeff, hp_deg] at hvieta
  rw [hvieta, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_multiset_prod]

/-- Vieta's coefficient modulus inequality: if $P$ has `natDegree = n` and all its roots lie in
$\{\|w\| \le 1\}$, then $\|c_0\| \le \|c_n\|$. -/
theorem norm_coeff_zero_le_norm_coeff_natDegree {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    ‖p.coeff 0‖ ≤ ‖p.coeff n‖ := by
  rw [norm_coeff_zero_eq_norm_coeff_natDegree_mul_prod hp_deg]
  refine mul_le_of_le_one_right (norm_nonneg _) (multiset_prod_le_one ?_ ?_)
  · intro x hx; obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg α
  · intro x hx; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; exact hroots α hα

/-- Equality characterization in Vieta's coefficient bound: under `p ≠ 0`, `p.natDegree = n`, and
`∀ α ∈ p.roots, ‖α‖ ≤ 1`, we have $\|c_0\| = \|c_n\|$ if and only if every root of $P$ has unit
modulus. -/
theorem norm_coeff_zero_eq_norm_coeff_natDegree_iff {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    ‖p.coeff 0‖ = ‖p.coeff n‖ ↔ ∀ α ∈ p.roots, ‖α‖ = 1 := by
  rw [norm_coeff_zero_eq_norm_coeff_natDegree_mul_prod hp_deg]
  have hcn_pos : 0 < ‖p.coeff n‖ := by
    rw [← hp_deg, ← Polynomial.leadingCoeff]
    exact norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have heq_one : ‖p.coeff n‖ * (p.roots.map norm).prod = ‖p.coeff n‖ ↔
      (p.roots.map norm).prod = 1 :=
    ⟨fun h ↦ mul_left_cancel₀ hcn_pos.ne' (by simpa using h), fun h ↦ by rw [h, mul_one]⟩
  rw [heq_one]
  refine ⟨fun hprod α hα ↦ by_contra fun hne ↦ ?_, fun hall ↦ ?_⟩
  · have hlt : ‖α‖ < 1 := lt_of_le_of_ne (hroots α hα) hne
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hα
    have hs_nn : ∀ x ∈ s.map norm, 0 ≤ x := fun x hx ↦ by
      obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg β
    have hs_le : (s.map norm).prod ≤ 1 := multiset_prod_le_one hs_nn fun x hx ↦ by
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
      exact hroots β (hs ▸ Multiset.mem_cons_of_mem hβ)
    have hprod_lt : (p.roots.map norm).prod < 1 := by
      rw [hs, Multiset.map_cons, Multiset.prod_cons]
      nlinarith [norm_nonneg α, Multiset.prod_nonneg hs_nn]
    exact hprod_lt.ne hprod
  · rw [Multiset.map_congr rfl hall, Multiset.map_const', Multiset.prod_replicate, one_pow]

/-! ### Blaschke–polynomial bridge -/

/-- The multiset of roots of $P$ lying strictly inside the open unit disk `Metric.ball 0 1`. -/
noncomputable def interiorRoots (p : ℂ[X]) : Multiset ℂ :=
  p.roots.filter fun α ↦ ‖α‖ < 1

/-- Definitional unfolding of `interiorRoots`. -/
theorem interiorRoots_def (p : ℂ[X]) :
    interiorRoots p = p.roots.filter fun α ↦ ‖α‖ < 1 := rfl

/-- `interiorRoots p` satisfies `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_interiorRoots (p : ℂ[X]) :
    Complex.IsUnitDiscBlaschkeZeros (interiorRoots p) :=
  fun _ hα ↦ (Multiset.mem_filter.mp hα).2

/-- The multiset of roots of $P$ lying on the unit circle `Metric.sphere 0 1`. -/
noncomputable def boundaryRoots (p : ℂ[X]) : Multiset ℂ :=
  p.roots.filter fun α ↦ ‖α‖ = 1

/-- Definitional unfolding of `boundaryRoots`. -/
theorem boundaryRoots_def (p : ℂ[X]) :
    boundaryRoots p = p.roots.filter fun α ↦ ‖α‖ = 1 := rfl

/-- Decomposition of `p.roots` into interior and boundary roots when all roots lie in the closed
unit disk. -/
theorem roots_eq_interiorRoots_add_boundaryRoots {p : ℂ[X]}
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    p.roots = interiorRoots p + boundaryRoots p := by
  classical
  have hsplit := (Multiset.filter_add_not (fun α : ℂ ↦ ‖α‖ < 1) p.roots).symm
  have hcongr : p.roots.filter (fun α : ℂ ↦ ¬ ‖α‖ < 1) = boundaryRoots p := by
    refine Multiset.filter_congr fun α hα ↦ ?_
    exact ⟨fun h ↦ le_antisymm (hroots α hα) (not_lt.mp h), fun h ↦ by linarith⟩
  rwa [hcongr] at hsplit

/-- Unimodularity of the phase factor for `polyBlaschke p` when `p ≠ 0`. -/
theorem norm_phasePoly_eq_one {p : ℂ[X]} (hp : p ≠ 0) :
    ‖(p.coeff p.natDegree / starRingEnd ℂ (p.coeff p.natDegree)) *
      ((boundaryRoots p).map fun β ↦ -β).prod‖ = 1 := by
  have hcn : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hcn), one_mul,
    norm_multiset_prod, Multiset.map_map]
  have hmap : ((boundaryRoots p).map (norm ∘ fun β ↦ -β)) =
      (boundaryRoots p).map fun _ ↦ (1 : ℝ) :=
    Multiset.map_congr rfl fun β hβ ↦ by simp [(Multiset.mem_filter.mp hβ).2]
  rw [hmap, Multiset.map_const', Multiset.prod_replicate, one_pow]

/-- The unimodular phase factor associated to `polyBlaschke p`. -/
noncomputable def phasePoly (p : ℂ[X]) : Circle :=
  if hp : p = 0 then 1
  else ⟨(p.coeff p.natDegree / starRingEnd ℂ (p.coeff p.natDegree)) *
    ((boundaryRoots p).map fun β ↦ -β).prod,
    mem_sphere_zero_iff_norm.mpr (norm_phasePoly_eq_one hp)⟩

/-- Coercion of `phasePoly p` to `ℂ` for `p ≠ 0`. -/
theorem coe_phasePoly {p : ℂ[X]} (hp : p ≠ 0) :
    (phasePoly p : ℂ) = (p.coeff p.natDegree / starRingEnd ℂ (p.coeff p.natDegree)) *
      ((boundaryRoots p).map fun β ↦ -β).prod := by
  simp [phasePoly, hp]

/-- Unimodularity of the normalized phase factor for `polyBlaschkeFixedOne p`. -/
theorem norm_phaseFixedOne_eq_one (p : ℂ[X]) :
    ‖((interiorRoots p).map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod‖ = 1 := by
  rw [norm_multiset_prod, Multiset.map_map]
  have hmap : ((interiorRoots p).map (norm ∘ fun α ↦ (1 - starRingEnd ℂ α) / (1 - α))) =
      (interiorRoots p).map fun _ ↦ (1 : ℝ) := by
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hα_lt : ‖α‖ < 1 := (Multiset.mem_filter.mp hα).2
    have h1α : (1 : ℂ) - α ≠ 0 := fun h0 ↦ by
      have heq : α = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one] at hα_lt
      exact lt_irrefl 1 hα_lt
    have hconj : 1 - starRingEnd ℂ α = starRingEnd ℂ (1 - α) := by simp
    simp only [Function.comp_apply, norm_div, hconj, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.mpr h1α)
  rw [hmap, Multiset.map_const', Multiset.prod_replicate, one_pow]

/-- The unimodular phase factor normalizing `polyBlaschkeFixedOne p` to take value `1` at `1`. -/
noncomputable def phaseFixedOne (p : ℂ[X]) : Circle :=
  ⟨((interiorRoots p).map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod,
    mem_sphere_zero_iff_norm.mpr (norm_phaseFixedOne_eq_one p)⟩

/-- Coercion of `phaseFixedOne p` to `ℂ`. -/
@[simp]
theorem coe_phaseFixedOne (p : ℂ[X]) :
    (phaseFixedOne p : ℂ) =
      ((interiorRoots p).map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod := rfl

/-- The Blaschke product associated to a complex polynomial $P$, matching
$P(z) / P^{*,n}(z)$ wherever $P^{*,n}(z) \ne 0$. -/
noncomputable def polyBlaschke (p : ℂ[X]) (z : ℂ) : ℂ :=
  Complex.blaschkeProduct (phasePoly p) (interiorRoots p) z

/-- Definitional unfolding of `polyBlaschke`. -/
theorem polyBlaschke_def (p : ℂ[X]) (z : ℂ) :
    polyBlaschke p z = Complex.blaschkeProduct (phasePoly p) (interiorRoots p) z := rfl

/-- Simp evaluation formula for `polyBlaschke`. -/
@[simp, grind =]
theorem polyBlaschke_apply (p : ℂ[X]) (z : ℂ) :
    polyBlaschke p z = Complex.blaschkeProduct (phasePoly p) (interiorRoots p) z := rfl

/-- The normalized Blaschke product associated to $P$ taking value $1$ at $z = 1$. -/
noncomputable def polyBlaschkeFixedOne (p : ℂ[X]) (z : ℂ) : ℂ :=
  Complex.blaschkeProduct (phaseFixedOne p) (interiorRoots p) z

/-- Definitional unfolding of `polyBlaschkeFixedOne`. -/
theorem polyBlaschkeFixedOne_def (p : ℂ[X]) (z : ℂ) :
    polyBlaschkeFixedOne p z = Complex.blaschkeProduct (phaseFixedOne p) (interiorRoots p) z := rfl

/-- Evaluation formula for `polyBlaschkeFixedOne`. -/
theorem polyBlaschkeFixedOne_apply (p : ℂ[X]) (z : ℂ) :
    polyBlaschkeFixedOne p z = Complex.blaschkeProduct (phaseFixedOne p) (interiorRoots p) z := rfl

/-- At $z = 1$, `polyBlaschkeFixedOne p 1 = 1` for every polynomial `p`. -/
@[simp]
theorem polyBlaschkeFixedOne_one (p : ℂ[X]) : polyBlaschkeFixedOne p 1 = 1 := by
  rw [polyBlaschkeFixedOne_def, Complex.blaschkeProduct_def, coe_phaseFixedOne]
  have h1 : ∀ α ∈ interiorRoots p,
      ((1 - starRingEnd ℂ α) / (1 - α)) * Complex.blaschkeFactor α 1 = 1 := by
    intro α hα
    have hα_lt : ‖α‖ < 1 := (Multiset.mem_filter.mp hα).2
    have h1α : (1 : ℂ) - α ≠ 0 := by
      intro h0
      have heq : α = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one] at hα_lt
      exact lt_irrefl 1 hα_lt
    have h1ca : (1 : ℂ) - starRingEnd ℂ α * 1 ≠ 0 :=
      Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
        (isUnitDiscBlaschkeZeros_interiorRoots p) hα (by simp : (1 : ℂ) ∈ closedBall 0 1)
    rw [mul_one] at h1ca
    rw [Complex.blaschkeFactor_def, mul_one]
    field_simp [h1α, h1ca]
  rw [← Multiset.prod_map_mul]
  have hmap : ((interiorRoots p).map fun α ↦
      ((1 - starRingEnd ℂ α) / (1 - α)) * Complex.blaschkeFactor α 1) =
      (interiorRoots p).map fun _ ↦ (1 : ℂ) :=
    Multiset.map_congr rfl h1
  rw [hmap, Multiset.map_const', Multiset.prod_replicate, one_pow]

private lemma conjReverse_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun α ↦ Polynomial.X - Polynomial.C α).prod.conjReverse s.card =
      (s.map fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons α s ih =>
    have hdeg1 : ∀ j > 1, (Polynomial.X - Polynomial.C α).coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      have hj1 : j ≠ 1 := by omega
      have hj0 : j ≠ 0 := by omega
      simp [hj0, hj1.symm]
    have hdeg_s : ∀ j > s.card,
        (s.map fun β ↦ Polynomial.X - Polynomial.C β).prod.coeff j = 0 := by
      intro j hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hnd : (s.map fun β ↦ Polynomial.X - Polynomial.C β).prod.natDegree = s.card :=
        Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s
      omega
    have hcr1 : (Polynomial.X - Polynomial.C α).conjReverse 1 =
        1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X := by
      rw [Polynomial.conjReverse_sub,
        show (Polynomial.X : ℂ[X]) = Polynomial.X ^ 1 by simp,
        Polynomial.conjReverse_X_pow (le_refl 1), Polynomial.conjReverse_C, Nat.sub_self,
        pow_zero, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm s.card 1,
      Polynomial.conjReverse_mul hdeg1 hdeg_s, hcr1, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma conjReverse_eq_C_mul_prod {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) :
    p.conjReverse n = Polynomial.C (starRingEnd ℂ (p.coeff n)) *
      (p.roots.map fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X).prod := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hfac := (IsAlgClosed.splits p).eq_prod_roots
  have hcard : p.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hp_deg
  conv_lhs =>
    rw [hfac, Polynomial.leadingCoeff, hp_deg, Polynomial.conjReverse_C_mul, ← hcard,
      conjReverse_prod_X_sub_C]
  rw [hcard]

private lemma eval_conjReverse_eq_prod {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (z : ℂ) :
    (p.conjReverse n).eval z = starRingEnd ℂ (p.coeff n) *
      (p.roots.map fun α ↦ 1 - starRingEnd ℂ α * z).prod := by
  rw [conjReverse_eq_C_mul_prod hp_deg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp

/-- Rational representation of `polyBlaschke`: wherever `(p.conjReverse n).eval z ≠ 0`,
`polyBlaschke p z = p.eval z / (p.conjReverse n).eval z`. -/
theorem polyBlaschke_eq_eval_div_conjReverse {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ}
    (hcrz : (p.conjReverse n).eval z ≠ 0) :
    polyBlaschke p z = p.eval z / (p.conjReverse n).eval z := by
  have hp_fac : p.eval z = p.coeff n * (p.roots.map fun α ↦ z - α).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, Polynomial.leadingCoeff, hp_deg]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hcr_fac := eval_conjReverse_eq_prod hp_deg z
  have hden_ne : ∀ α ∈ p.roots, 1 - starRingEnd ℂ α * z ≠ 0 := fun α hα h0 ↦ by
    rw [hcr_fac, Ne, mul_eq_zero] at hcrz
    exact hcrz (Or.inr (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α, hα, h0⟩)))
  have hsplit := roots_eq_interiorRoots_add_boundaryRoots hroots
  have hnum_split : (p.roots.map fun α ↦ z - α).prod =
      ((interiorRoots p).map fun α ↦ z - α).prod * ((boundaryRoots p).map fun β ↦ z - β).prod := by
    rw [hsplit, Multiset.map_add, Multiset.prod_add]
  have hden_split : (p.roots.map fun α ↦ 1 - starRingEnd ℂ α * z).prod =
      ((interiorRoots p).map fun α ↦ 1 - starRingEnd ℂ α * z).prod *
        ((boundaryRoots p).map fun β ↦ 1 - starRingEnd ℂ β * z).prod := by
    rw [hsplit, Multiset.map_add, Multiset.prod_add]
  have hbdry_quot : ((boundaryRoots p).map fun β ↦ z - β).prod /
      ((boundaryRoots p).map fun β ↦ 1 - starRingEnd ℂ β * z).prod =
      ((boundaryRoots p).map fun β ↦ -β).prod := by
    rw [← Multiset.prod_map_div]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β hβ ↦ ?_)
    have hβ_conj : β * starRingEnd ℂ β = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (Multiset.mem_filter.mp hβ).2, one_pow,
        Complex.ofReal_one]
    rw [div_eq_iff (hden_ne β (Multiset.mem_filter.mp hβ).1)]
    linear_combination -z * hβ_conj
  have hint_quot : ((interiorRoots p).map fun α ↦ z - α).prod /
      ((interiorRoots p).map fun α ↦ 1 - starRingEnd ℂ α * z).prod =
      ((interiorRoots p).map fun α ↦ Complex.blaschkeFactor α z).prod := by
    rw [← Multiset.prod_map_div]; rfl
  rw [hp_fac, hcr_fac, hnum_split, hden_split, polyBlaschke_def, Complex.blaschkeProduct_def,
    coe_phasePoly hp0, hp_deg, ← hint_quot, ← hbdry_quot]
  ring

/-- Algebraic identity for `phaseFixedOne` when $P(1) \ne 0$:
`((conj (p.coeff n) / p.coeff n) * (p.roots.map fun α ↦ (1 - conj α) / (1 - α)).prod) =
conj (p.eval 1) / p.eval 1`. -/
theorem conj_eval_one_div_eval_one_eq {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) :
    (starRingEnd ℂ (p.coeff n) / p.coeff n) *
        (p.roots.map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod =
      starRingEnd ℂ (p.eval 1) / p.eval 1 := by
  have hp1 : p.eval 1 = p.coeff n * (p.roots.map fun α ↦ 1 - α).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, Polynomial.leadingCoeff, hp_deg]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hconj1 : starRingEnd ℂ (p.eval 1) =
      starRingEnd ℂ (p.coeff n) * (p.roots.map fun α ↦ 1 - starRingEnd ℂ α).prod := by
    rw [hp1, map_mul, map_multiset_prod, Multiset.map_map]; simp
  rw [hconj1, hp1, Multiset.prod_map_div]; ring

/-- Rational representation of `polyBlaschkeFixedOne`: when $P(1) \ne 0$, wherever
`(p.conjReverse n).eval z ≠ 0`, `polyBlaschkeFixedOne p z` equals
`((conj (p.coeff n) / p.coeff n) * (p.roots.map fun α ↦ (1 - conj α) / (1 - α)).prod) *
(p.eval z / (p.conjReverse n).eval z)`. -/
theorem polyBlaschkeFixedOne_eq {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) (hp1 : p.eval 1 ≠ 0) {z : ℂ}
    (hcrz : (p.conjReverse n).eval z ≠ 0) :
    polyBlaschkeFixedOne p z =
      ((starRingEnd ℂ (p.coeff n) / p.coeff n) *
        (p.roots.map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod) *
        (p.eval z / (p.conjReverse n).eval z) := by
  rw [← polyBlaschke_eq_eval_div_conjReverse hp_deg hp0 hroots hcrz, polyBlaschkeFixedOne_def,
    polyBlaschke_def, Complex.blaschkeProduct_def, Complex.blaschkeProduct_def, coe_phaseFixedOne,
    coe_phasePoly hp0, hp_deg]
  have hcn_ne : p.coeff n ≠ 0 := by
    rw [← hp_deg, ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hprod_split : (p.roots.map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod =
      ((interiorRoots p).map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod *
        ((boundaryRoots p).map fun β ↦ (1 - starRingEnd ℂ β) / (1 - β)).prod := by
    rw [roots_eq_interiorRoots_add_boundaryRoots hroots, Multiset.map_add, Multiset.prod_add]
  have hbdry_inv : ((boundaryRoots p).map fun β ↦ (1 - starRingEnd ℂ β) / (1 - β)).prod *
      ((boundaryRoots p).map fun β ↦ -β).prod = 1 := by
    rw [← Multiset.prod_map_mul]
    have hmap : ((boundaryRoots p).map fun β ↦ ((1 - starRingEnd ℂ β) / (1 - β)) * (-β)) =
        (boundaryRoots p).map fun _ ↦ (1 : ℂ) := by
      refine Multiset.map_congr rfl fun β hβ ↦ ?_
      have hβ_ne1 : (1 : ℂ) - β ≠ 0 := fun h0 ↦
        hp1 ((sub_eq_zero.mp h0).symm ▸ (Polynomial.mem_roots hp0).mp (Multiset.mem_filter.mp hβ).1)
      have hβ_conj : β * starRingEnd ℂ β = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (Multiset.mem_filter.mp hβ).2, one_pow,
          Complex.ofReal_one]
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hβ_ne1]
      linear_combination hβ_conj
    rw [hmap, Multiset.map_const', Multiset.prod_replicate, one_pow]
  rw [hprod_split]
  calc
    ((interiorRoots p).map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod *
        ((interiorRoots p).map fun α ↦ Complex.blaschkeFactor α z).prod =
      ((starRingEnd ℂ (p.coeff n) / p.coeff n) * (p.coeff n / starRingEnd ℂ (p.coeff n))) *
        (((boundaryRoots p).map fun β ↦ (1 - starRingEnd ℂ β) / (1 - β)).prod *
          ((boundaryRoots p).map fun β ↦ -β).prod) *
        ((interiorRoots p).map fun α ↦ (1 - starRingEnd ℂ α) / (1 - α)).prod *
        ((interiorRoots p).map fun α ↦ Complex.blaschkeFactor α z).prod := by
      rw [div_mul_div_cancel₀ hcn_ne, div_self ((map_ne_zero (starRingEnd ℂ)).mpr hcn_ne),
        hbdry_inv, one_mul, one_mul]
    _ = _ := by ring

/-- Rational representation of `polyBlaschkeFixedOne` in terms of $\overline{P(1)} / P(1)$. -/
theorem polyBlaschkeFixedOne_eq_conj_eval_one_mul {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) (hp1 : p.eval 1 ≠ 0) {z : ℂ}
    (hcrz : (p.conjReverse n).eval z ≠ 0) :
    polyBlaschkeFixedOne p z =
      (starRingEnd ℂ (p.eval 1) / p.eval 1) * (p.eval z / (p.conjReverse n).eval z) := by
  rw [polyBlaschkeFixedOne_eq hp_deg hp0 hroots hp1 hcrz, conj_eval_one_div_eval_one_eq hp_deg]

/-- `polyBlaschke p` is analytic on neighborhoods on the closed unit disk `Metric.closedBall 0 1`.
-/
theorem analyticOnNhd_polyBlaschke (p : ℂ[X]) :
    AnalyticOnNhd ℂ (polyBlaschke p) (closedBall (0 : ℂ) 1) :=
  Complex.analyticOnNhd_blaschkeProduct_closedBall (phasePoly p)
    (isUnitDiscBlaschkeZeros_interiorRoots p)

/-- `polyBlaschkeFixedOne p` is analytic on neighborhoods on `Metric.closedBall 0 1`. -/
theorem analyticOnNhd_polyBlaschkeFixedOne (p : ℂ[X]) :
    AnalyticOnNhd ℂ (polyBlaschkeFixedOne p) (closedBall (0 : ℂ) 1) :=
  Complex.analyticOnNhd_blaschkeProduct_closedBall (phaseFixedOne p)
    (isUnitDiscBlaschkeZeros_interiorRoots p)

/-- On the unit circle, `polyBlaschke p` has unit modulus. -/
theorem norm_polyBlaschke_eq_one (p : ℂ[X]) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖polyBlaschke p z‖ = 1 :=
  Complex.norm_blaschkeProduct_eq_one (phasePoly p) (isUnitDiscBlaschkeZeros_interiorRoots p) hz

/-- On the unit circle, `polyBlaschkeFixedOne p` has unit modulus. -/
theorem norm_polyBlaschkeFixedOne_eq_one (p : ℂ[X]) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖polyBlaschkeFixedOne p z‖ = 1 :=
  Complex.norm_blaschkeProduct_eq_one (phaseFixedOne p)
    (isUnitDiscBlaschkeZeros_interiorRoots p) hz

private lemma mapsTo_mul_blaschkeProduct_ball (u : Circle) (p : ℂ[X]) :
    MapsTo (fun z ↦ z * Complex.blaschkeProduct u (interiorRoots p) z)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul]
  have hle := Complex.norm_blaschkeProduct_le_one u (isUnitDiscBlaschkeZeros_interiorRoots p) hz
  calc
    ‖z‖ * ‖Complex.blaschkeProduct u (interiorRoots p) z‖ ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg z)
    _ = ‖z‖ := mul_one _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma isSchwarzMap_mul_blaschkeProduct (u : Circle) (p : ℂ[X]) :
    Complex.IsSchwarzMap (fun z ↦ z * Complex.blaschkeProduct u (interiorRoots p) z) :=
  Complex.isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.mul
        ((Complex.analyticOnNhd_blaschkeProduct_closedBall u
          (isUnitDiscBlaschkeZeros_interiorRoots p)).differentiableOn.mono
            ball_subset_closedBall),
      mapsTo_mul_blaschkeProduct_ball u p, zero_mul _⟩

/-- The map $z \mapsto z\,\mathrm{polyBlaschke}(P, z)$ maps `Metric.ball 0 1` into itself. -/
theorem mapsTo_mul_polyBlaschke_ball (p : ℂ[X]) :
    MapsTo (fun z ↦ z * polyBlaschke p z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  mapsTo_mul_blaschkeProduct_ball (phasePoly p) p

/-- The map $z \mapsto z\,\mathrm{polyBlaschkeFixedOne}(P, z)$ maps `Metric.ball 0 1` into
itself. -/
theorem mapsTo_mul_polyBlaschkeFixedOne_ball (p : ℂ[X]) :
    MapsTo (fun z ↦ z * polyBlaschkeFixedOne p z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  mapsTo_mul_blaschkeProduct_ball (phaseFixedOne p) p

/-- The map $z \mapsto z\,\mathrm{polyBlaschke}(P, z)$ belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_mul_polyBlaschke (p : ℂ[X]) :
    Complex.IsSchwarzMap (fun z ↦ z * polyBlaschke p z) :=
  isSchwarzMap_mul_blaschkeProduct (phasePoly p) p

/-- The map $z \mapsto z\,\mathrm{polyBlaschkeFixedOne}(P, z)$ belongs to `Complex.IsSchwarzMap`.
-/
theorem isSchwarzMap_mul_polyBlaschkeFixedOne (p : ℂ[X]) :
    Complex.IsSchwarzMap (fun z ↦ z * polyBlaschkeFixedOne p z) :=
  isSchwarzMap_mul_blaschkeProduct (phaseFixedOne p) p

private lemma eval_conjReverse_ne_zero {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    (p.conjReverse n).eval z ≠ 0 := by
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hcr_norm := Polynomial.norm_eval_conjReverse_of_norm_eq_one hdeg hz
  intro h0
  rw [h0, norm_zero] at hcr_norm
  exact hpz (norm_eq_zero.mp hcr_norm.symm)

private lemma mul_deriv_div_conjReverse_eq {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    z * (p.conjReverse n).derivative.eval z / (p.conjReverse n).eval z =
      (n : ℂ) - starRingEnd ℂ (z * p.derivative.eval z / p.eval z) := by
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hcr_val := Polynomial.eval_conjReverse_of_norm_eq_one hdeg hz
  have hcr_der := Polynomial.mul_eval_derivative_conjReverse_of_norm_eq_one hdeg hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hpow_ne : z ^ n ≠ 0 := pow_ne_zero n hz0
  have hzp0 : z ^ n * starRingEnd ℂ (p.eval z) ≠ 0 := by
    rw [← hcr_val]
    exact eval_conjReverse_ne_zero hp_deg hz hpz
  have hcp0 : starRingEnd ℂ (p.eval z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hpz
  rw [hcr_der, hcr_val, sub_div, mul_div_cancel_right₀ _ hzp0, map_div₀]
  congr 1
  field_simp [hpow_ne, hcp0]

private lemma eval_conjReverse_zero {p : ℂ[X]} (n : ℕ) :
    (p.conjReverse n).eval 0 = starRingEnd ℂ (p.coeff n) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_conjReverse]
  simp

private lemma ne_zero_of_natDegree_eq_of_one_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp_deg : p.natDegree = n) : p ≠ 0 := by
  rintro rfl
  simp at hp_deg
  omega

private lemma coeff_natDegree_ne_zero {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) : p.coeff n ≠ 0 := by
  rw [← hp_deg, ← Polynomial.leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0

private lemma deriv_mul_at_zero {B : ℂ → ℂ} (hB : DifferentiableAt ℂ B 0) :
    deriv (fun w ↦ w * B w) 0 = B 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).fun_mul hB.hasDerivAt
  have hval : 1 * B 0 + 0 * deriv B 0 = B 0 := by ring
  rw [hval] at h
  exact h.deriv

private lemma hasDerivAt_eval_div_conjReverse {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    HasDerivAt (fun w ↦ p.eval w / (p.conjReverse n).eval w)
      ((lambdaRot p n z : ℂ) * (p.eval z / (p.conjReverse n).eval z) / z) z := by
  have hcrz := eval_conjReverse_ne_zero hp_deg hz hpz
  have hq := (p.hasDerivAt z).div ((p.conjReverse n).hasDerivAt z) hcrz
  refine hq.congr_deriv ?_
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hdiff_log : z * p.derivative.eval z / p.eval z -
      z * (p.conjReverse n).derivative.eval z / (p.conjReverse n).eval z =
      (lambdaRot p n z : ℂ) := by
    rw [mul_deriv_div_conjReverse_eq hp_deg hz hpz, lambdaRot_def]
    have hsum := Complex.add_conj (z * p.derivative.eval z / p.eval z)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hsum
    rw [rotSpeed_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    linear_combination hsum
  calc
    (p.derivative.eval z * (p.conjReverse n).eval z -
        p.eval z * (p.conjReverse n).derivative.eval z) / (p.conjReverse n).eval z ^ 2 =
      (z * p.derivative.eval z / p.eval z -
          z * (p.conjReverse n).derivative.eval z / (p.conjReverse n).eval z) *
        (p.eval z / (p.conjReverse n).eval z) / z := by field_simp [hpz, hcrz, hz0]
    _ = (lambdaRot p n z : ℂ) * (p.eval z / (p.conjReverse n).eval z) / z := by rw [hdiff_log]

/-- Boundary derivative formula for `polyBlaschke`: on `‖z‖ = 1` away from roots of `p`,
`polyBlaschke p` has complex derivative `(lambdaRot p n z : ℂ) * polyBlaschke p z / z` at `z`. -/
theorem hasDerivAt_polyBlaschke {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    HasDerivAt (polyBlaschke p) ((lambdaRot p n z : ℂ) * polyBlaschke p z / z) z := by
  have hcrz := eval_conjReverse_ne_zero hp_deg hz hpz
  have hev : polyBlaschke p =ᶠ[𝓝 z] fun w ↦ p.eval w / (p.conjReverse n).eval w := by
    filter_upwards [(p.conjReverse n).continuous.continuousAt.eventually_ne hcrz] with w hw
    exact polyBlaschke_eq_eval_div_conjReverse hp_deg hp0 hroots hw
  have hq := hasDerivAt_eval_div_conjReverse hp_deg hz hpz
  rw [← polyBlaschke_eq_eval_div_conjReverse hp_deg hp0 hroots hcrz] at hq
  exact hq.congr_of_eventuallyEq hev

/-- Boundary logarithmic derivative identity for `polyBlaschke`:
`z * deriv (polyBlaschke p) z / polyBlaschke p z = (lambdaRot p n z : ℂ)`. -/
theorem mul_deriv_div_polyBlaschke_eq {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    z * deriv (polyBlaschke p) z / polyBlaschke p z = (lambdaRot p n z : ℂ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hB0 : polyBlaschke p z ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hn := norm_polyBlaschke_eq_one p (mem_sphere_zero_iff_norm.mpr hz)
    rwa [h0, norm_zero] at hn
  rw [(hasDerivAt_polyBlaschke hp_deg hp0 hroots hz hpz).deriv]
  field_simp [hz0, hB0]

/-- Boundary derivative formula for $w \mapsto w\,\mathrm{polyBlaschke}(P, w)$ at $z$ with
$\|z\| = 1$ and $P(z) \ne 0$. -/
theorem hasDerivAt_mul_polyBlaschke {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    HasDerivAt (fun w ↦ w * polyBlaschke p w)
      (((lambdaRot p n z + 1 : ℝ) : ℂ) * polyBlaschke p z) z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  refine ((hasDerivAt_id' z).fun_mul
    (hasDerivAt_polyBlaschke hp_deg hp0 hroots hz hpz)).congr_deriv ?_
  push_cast; field_simp [hz0]; ring

/-- Boundary derivative modulus for $w \mapsto w\,\mathrm{polyBlaschke}(P, w)$:
`‖deriv (fun w ↦ w * polyBlaschke p w) z‖ = lambdaRot p n z + 1`. -/
theorem norm_deriv_mul_polyBlaschke_eq_lambdaRot_add_one {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    ‖deriv (fun w ↦ w * polyBlaschke p w) z‖ = lambdaRot p n z + 1 := by
  rw [(hasDerivAt_mul_polyBlaschke hp_deg hp0 hroots hz hpz).deriv, norm_mul,
    norm_polyBlaschke_eq_one p (mem_sphere_zero_iff_norm.mpr hz), mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by linarith [lambdaRot_nonneg hp_deg hp0 hroots hz hpz])

/-- Boundary derivative formula for `polyBlaschkeFixedOne`: when $P(1) \ne 0$, on $\|z\| = 1$
away from roots of $P$, `polyBlaschkeFixedOne p` has complex derivative
`(lambdaRot p n z : ℂ) * polyBlaschkeFixedOne p z / z` at `z`. -/
theorem hasDerivAt_polyBlaschkeFixedOne {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) (hp1 : p.eval 1 ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    HasDerivAt (polyBlaschkeFixedOne p)
      ((lambdaRot p n z : ℂ) * polyBlaschkeFixedOne p z / z) z := by
  have hcrz := eval_conjReverse_ne_zero hp_deg hz hpz
  let c : ℂ := starRingEnd ℂ (p.eval 1) / p.eval 1
  have hev : polyBlaschkeFixedOne p =ᶠ[𝓝 z]
      fun w ↦ c * (p.eval w / (p.conjReverse n).eval w) := by
    filter_upwards [(p.conjReverse n).continuous.continuousAt.eventually_ne hcrz] with w hw
    exact polyBlaschkeFixedOne_eq_conj_eval_one_mul hp_deg hp0 hroots hp1 hw
  have hq := (hasDerivAt_eval_div_conjReverse hp_deg hz hpz).const_mul c
  have hval := polyBlaschkeFixedOne_eq_conj_eval_one_mul hp_deg hp0 hroots hp1 hcrz
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [c] at hval ⊢
  rw [hval]
  ring

/-- Boundary logarithmic derivative identity for `polyBlaschkeFixedOne`:
`z * deriv (polyBlaschkeFixedOne p) z / polyBlaschkeFixedOne p z = (lambdaRot p n z : ℂ)`. -/
theorem mul_deriv_div_polyBlaschkeFixedOne_eq {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) (hp1 : p.eval 1 ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    z * deriv (polyBlaschkeFixedOne p) z / polyBlaschkeFixedOne p z = (lambdaRot p n z : ℂ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hB0 : polyBlaschkeFixedOne p z ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hn := norm_polyBlaschkeFixedOne_eq_one p (mem_sphere_zero_iff_norm.mpr hz)
    rwa [h0, norm_zero] at hn
  rw [(hasDerivAt_polyBlaschkeFixedOne hp_deg hp0 hroots hp1 hz hpz).deriv]
  field_simp [hz0, hB0]

/-- Boundary derivative modulus for `polyBlaschkeFixedOne`:
`‖deriv (polyBlaschkeFixedOne p) z‖ = lambdaRot p n z`. -/
theorem norm_deriv_polyBlaschkeFixedOne_eq_lambdaRot {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1)
    (hp1 : p.eval 1 ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    ‖deriv (polyBlaschkeFixedOne p) z‖ = lambdaRot p n z := by
  rw [(hasDerivAt_polyBlaschkeFixedOne hp_deg hp0 hroots hp1 hz hpz).deriv, norm_div, norm_mul,
    norm_polyBlaschkeFixedOne_eq_one p (mem_sphere_zero_iff_norm.mpr hz), hz, mul_one, div_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (lambdaRot_nonneg hp_deg hp0 hroots hz hpz)

/-- Boundary derivative formula for $w \mapsto w\,\mathrm{polyBlaschkeFixedOne}(P, w)$. -/
theorem hasDerivAt_mul_polyBlaschkeFixedOne {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) (hp1 : p.eval 1 ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    HasDerivAt (fun w ↦ w * polyBlaschkeFixedOne p w)
      (((lambdaRot p n z + 1 : ℝ) : ℂ) * polyBlaschkeFixedOne p z) z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  refine ((hasDerivAt_id' z).fun_mul
    (hasDerivAt_polyBlaschkeFixedOne hp_deg hp0 hroots hp1 hz hpz)).congr_deriv ?_
  push_cast; field_simp [hz0]; ring

/-- Boundary derivative modulus for $w \mapsto w\,\mathrm{polyBlaschkeFixedOne}(P, w)$:
`‖deriv (fun w ↦ w * polyBlaschkeFixedOne p w) z‖ = lambdaRot p n z + 1`. -/
theorem norm_deriv_mul_polyBlaschkeFixedOne_eq_lambdaRot_add_one {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1)
    (hp1 : p.eval 1 ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    ‖deriv (fun w ↦ w * polyBlaschkeFixedOne p w) z‖ = lambdaRot p n z + 1 := by
  rw [(hasDerivAt_mul_polyBlaschkeFixedOne hp_deg hp0 hroots hp1 hz hpz).deriv, norm_mul,
    norm_polyBlaschkeFixedOne_eq_one p (mem_sphere_zero_iff_norm.mpr hz), mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by linarith [lambdaRot_nonneg hp_deg hp0 hroots hz hpz])

/-- First derivative at the origin of $w \mapsto w\,\mathrm{polyBlaschke}(P, w)$:
`deriv (fun w ↦ w * polyBlaschke p w) 0 = p.coeff 0 / starRingEnd ℂ (p.coeff n)`. -/
theorem deriv_mul_polyBlaschke_zero {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n) (hp0 : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    deriv (fun w ↦ w * polyBlaschke p w) 0 = p.coeff 0 / starRingEnd ℂ (p.coeff n) := by
  have hB0 : DifferentiableAt ℂ (polyBlaschke p) 0 :=
    (analyticOnNhd_polyBlaschke p 0 (mem_closedBall_self zero_le_one)).differentiableAt
  have hcr0_ne : (p.conjReverse n).eval 0 ≠ 0 := by
    rw [eval_conjReverse_zero]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (coeff_natDegree_ne_zero hp_deg hp0)
  rw [deriv_mul_at_zero hB0, polyBlaschke_eq_eval_div_conjReverse hp_deg hp0 hroots hcr0_ne,
    eval_conjReverse_zero, ← Polynomial.coeff_zero_eq_eval_zero]

/-- Second Taylor coefficient at the origin of $w \mapsto w\,\mathrm{polyBlaschke}(P, w)$:
for $n \ge 1$,
`iteratedDeriv 2 (fun w ↦ w * polyBlaschke p w) 0 / 2 =
  (p.coeff 1 * conj (p.coeff n) - p.coeff 0 * conj (p.coeff (n - 1))) / (conj (p.coeff n)) ^ 2`.
-/
theorem iteratedDeriv_two_mul_polyBlaschke_zero_div_two {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp_deg : p.natDegree = n) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    iteratedDeriv 2 (fun w ↦ w * polyBlaschke p w) 0 / 2 =
      (p.coeff 1 * starRingEnd ℂ (p.coeff n) - p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))) /
        (starRingEnd ℂ (p.coeff n)) ^ 2 := by
  have hp0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hconj_cn_ne : starRingEnd ℂ (p.coeff n) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (coeff_natDegree_ne_zero hp_deg hp0)
  let f : ℂ → ℂ := fun w ↦ w * polyBlaschke p w
  let Q : ℂ → ℂ := fun w ↦ (p.conjReverse n).eval w
  have hQ0 : Q 0 = starRingEnd ℂ (p.coeff n) := eval_conjReverse_zero n
  have hQ0_ne : Q 0 ≠ 0 := hQ0 ▸ hconj_cn_ne
  have hev : (fun w ↦ f w * Q w) =ᶠ[𝓝 0] (fun w ↦ (Polynomial.X * p).eval w) := by
    filter_upwards [(p.conjReverse n).continuous.continuousAt.eventually_ne hQ0_ne] with w hw
    dsimp only [f, Q]
    rw [polyBlaschke_eq_eval_div_conjReverse hp_deg hp0 hroots hw, Polynomial.eval_mul,
      Polynomial.eval_X, mul_assoc, div_mul_cancel₀ _ hw]
  have hcont_f : ContDiffAt ℂ 2 f 0 :=
    (analyticAt_id.mul (analyticOnNhd_polyBlaschke p 0
      (mem_closedBall_self zero_le_one))).contDiffAt
  have hcont_Q : ContDiffAt ℂ 2 Q 0 := by
    have hsum : Q = fun w : ℂ ↦
        ∑ i ∈ Finset.range ((p.conjReverse n).natDegree + 1),
          (p.conjReverse n).coeff i * w ^ i :=
      funext fun w ↦ (p.conjReverse n).eval_eq_sum_range w
    rw [hsum]
    exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)
  have hleib : iteratedDeriv 2 (fun w ↦ f w * Q w) 0 =
      f 0 * iteratedDeriv 2 Q 0 + 2 * deriv f 0 * deriv Q 0 + iteratedDeriv 2 f 0 * Q 0 := by
    have h := iteratedDeriv_mul hcont_f hcont_Q
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, iteratedDeriv_zero,
      iteratedDeriv_one] at h
    simpa [Pi.mul_def] using h
  have hderiv_Q : deriv Q 0 = starRingEnd ℂ (p.coeff (n - 1)) := by
    change deriv (fun w ↦ (p.conjReverse n).eval w) 0 = _
    rw [Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [Polynomial.coeff_conjReverse, ite_eq_left hn]
  have hiter_Xp : iteratedDeriv 2 (fun w ↦ (Polynomial.X * p).eval w) 0 = 2 * p.coeff 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hder1 : deriv (fun w ↦ (Polynomial.X * p).eval w) =
        fun w ↦ (Polynomial.X * p).derivative.eval w := funext fun w ↦ (Polynomial.X * p).deriv
    rw [hder1, Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    simp [Polynomial.coeff_X_mul]; ring
  rw [(hev.iteratedDeriv 2).eq_of_nhds, hiter_Xp, show f 0 = 0 by simp [f], zero_mul, zero_add,
    deriv_mul_polyBlaschke_zero hp_deg hp0 hroots, hderiv_Q, hQ0] at hleib
  have h2f : iteratedDeriv 2 f 0 * (starRingEnd ℂ (p.coeff n)) ^ 2 =
      2 * (p.coeff 1 * starRingEnd ℂ (p.coeff n) -
        p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))) := by
    have hmul := congrArg (· * starRingEnd ℂ (p.coeff n)) hleib
    field_simp [hconj_cn_ne] at hmul
    linear_combination -hmul
  field_simp [hconj_cn_ne]
  linear_combination h2f

/-- First derivative at the origin of $w \mapsto w\,\mathrm{polyBlaschkeFixedOne}(P, w)$:
when $P(1) \ne 0$,
`deriv (fun w ↦ w * polyBlaschkeFixedOne p w) 0 =
  p.coeff 0 * starRingEnd ℂ (p.eval 1) / (starRingEnd ℂ (p.coeff n) * p.eval 1)`. -/
theorem deriv_mul_polyBlaschkeFixedOne_zero {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) (hp1 : p.eval 1 ≠ 0) :
    deriv (fun w ↦ w * polyBlaschkeFixedOne p w) 0 =
      p.coeff 0 * starRingEnd ℂ (p.eval 1) / (starRingEnd ℂ (p.coeff n) * p.eval 1) := by
  have hB0 : DifferentiableAt ℂ (polyBlaschkeFixedOne p) 0 :=
    (analyticOnNhd_polyBlaschkeFixedOne p 0 (mem_closedBall_self zero_le_one)).differentiableAt
  have hcr0_ne : (p.conjReverse n).eval 0 ≠ 0 := by
    rw [eval_conjReverse_zero]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (coeff_natDegree_ne_zero hp_deg hp0)
  rw [deriv_mul_at_zero hB0,
    polyBlaschkeFixedOne_eq_conj_eval_one_mul hp_deg hp0 hroots hp1 hcr0_ne,
    eval_conjReverse_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  ring

/-! ### Sharpened Section 1 coefficient bounds and exterior counterpart -/

/-- Dubinin's coefficient-sharpened rotation lower bound in terms of `lambdaRot`: for $n \ge 1$
and $P$ of degree $n$ with all roots in $\{\|w\| \le 1\}$,
`((‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖)) ≤ lambdaRot p n z` on $\|z\| = 1$
away from roots of $P$. -/
theorem lambdaRot_ge_coeff_ratio {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    (‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖) ≤ lambdaRot p n z := by
  have hp0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hcn_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr (coeff_natDegree_ne_zero hp_deg hp0)
  have hsum_pos : 0 < ‖p.coeff n‖ + ‖p.coeff 0‖ := by positivity
  let f : ℂ → ℂ := fun w ↦ w * polyBlaschke p w
  have hf := isSchwarzMap_mul_polyBlaschke p
  have hfz : ‖f z‖ = 1 := by
    dsimp only [f]
    rw [norm_mul, hz, one_mul, norm_polyBlaschke_eq_one p (mem_sphere_zero_iff_norm.mpr hz)]
  have hf_diff : DifferentiableAt ℂ f z := differentiableAt_id.mul
    ((analyticOnNhd_polyBlaschke p z (mem_closedBall_zero_iff.mpr hz.le)).differentiableAt)
  have hosser := Complex.two_div_le_norm_deriv_of_differentiableAt hf hz hfz hf_diff
  have hd0 : ‖deriv f 0‖ = ‖p.coeff 0‖ / ‖p.coeff n‖ := by
    dsimp only [f]
    rw [deriv_mul_polyBlaschke_zero hp_deg hp0 hroots, norm_div, Complex.norm_conj]
  rw [hd0, norm_deriv_mul_polyBlaschke_eq_lambdaRot_add_one hp_deg hp0 hroots hz hpz] at hosser
  have hfrac : 2 / (1 + ‖p.coeff 0‖ / ‖p.coeff n‖) - 1 =
      (‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖) := by
    field_simp [hcn_pos.ne', hsum_pos.ne']; ring
  linarith

/-- Dubinin's coefficient-sharpened rotation lower bound: for $n \ge 1$ and $P$ of degree $n$ with
all roots in $\{\|w\| \le 1\}$,
`n / 2 + (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) ≤ rotSpeed p z`
on $\|z\| = 1$ away from roots of $P$. -/
theorem rotSpeed_ge_half_deg_add_coeff_ratio {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp_deg : p.natDegree = n) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hpz : p.eval z ≠ 0) :
    (n : ℝ) / 2 + (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) ≤
      rotSpeed p z := by
  have h := lambdaRot_ge_coeff_ratio hn hp_deg hroots hz hpz
  rw [lambdaRot_def] at h
  have hsum_pos : 0 < ‖p.coeff n‖ + ‖p.coeff 0‖ :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr
      (coeff_natDegree_ne_zero hp_deg (ne_zero_of_natDegree_eq_of_one_le hn hp_deg)))
      (norm_nonneg _)
  have hhalf : (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) =
      ((‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖)) / 2 := by
    field_simp [hsum_pos.ne']
  linarith

/-- Exterior counterpart to Dubinin's rotation bound: if $n \ge 1$, $P$ has degree $n$, and all
roots of $P$ lie in $\{\|w\| \ge 1\}$, then on $\|z\| = 1$ away from roots of $P$,
`rotSpeed p z ≤ n / 2 + (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) ≤ n / 2`.
-/
theorem rotSpeed_le_half_deg_add_coeff_ratio_of_roots_ge_one {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp_deg : p.natDegree = n) (hroots : ∀ α ∈ p.roots, 1 ≤ ‖α‖) {z : ℂ} (hz : ‖z‖ = 1)
    (hpz : p.eval z ≠ 0) :
    rotSpeed p z ≤
        (n : ℝ) / 2 + (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) ∧
      (n : ℝ) / 2 + (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) ≤
        (n : ℝ) / 2 := by
  have hp0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hc0_ne : p.coeff 0 ≠ 0 := fun h0 ↦ by
    have h1 := hroots 0 ((Polynomial.mem_roots hp0).mpr
      (by rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, h0]))
    rw [norm_zero] at h1; linarith
  let q : ℂ[X] := p.conjReverse n
  have hq_n : q.coeff n = starRingEnd ℂ (p.coeff 0) := by simp [q, Polynomial.coeff_conjReverse]
  have hq_0 : q.coeff 0 = starRingEnd ℂ (p.coeff n) := by simp [q, Polynomial.coeff_conjReverse]
  have hq_deg : q.natDegree = n := le_antisymm
    (Polynomial.natDegree_le_of_degree_le (Polynomial.degree_conjReverse_le n p))
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [hq_n]; exact (map_ne_zero (starRingEnd ℂ)).mpr hc0_ne))
  have hdeg_p : ∀ j > n, p.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hzero_p : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0 := fun w hw h0 ↦ by
    linarith [hroots w ((Polynomial.mem_roots hp0).mpr h0)]
  have hq_roots : ∀ α ∈ q.roots, ‖α‖ ≤ 1 := fun α hα ↦ by
    simpa using Polynomial.norm_le_inv_of_isRoot_conjReverse hdeg_p one_pos hzero_p
      (Polynomial.isRoot_of_mem_roots hα)
  have hqz : q.eval z ≠ 0 := eval_conjReverse_ne_zero hp_deg hz hpz
  have hq_bound := rotSpeed_ge_half_deg_add_coeff_ratio hn hq_deg hq_roots hz hqz
  have hq_le := norm_coeff_zero_le_norm_coeff_natDegree hq_deg hq_roots
  rw [hq_n, hq_0, Complex.norm_conj, Complex.norm_conj] at hq_bound hq_le
  have hrot_dual : rotSpeed q z = (n : ℝ) - rotSpeed p z := by
    rw [rotSpeed_def, rotSpeed_def, show z * q.derivative.eval z / q.eval z =
      (n : ℂ) - starRingEnd ℂ (z * p.derivative.eval z / p.eval z) from
      mul_deriv_div_conjReverse_eq hp_deg hz hpz, Complex.sub_re, Complex.natCast_re,
      Complex.conj_re]
  have hsum_pos : 0 < ‖p.coeff n‖ + ‖p.coeff 0‖ :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hc0_ne)
  refine ⟨?_, ?_⟩
  · have hstep : (n : ℝ) / 2 + (‖p.coeff 0‖ - ‖p.coeff n‖) / (2 * (‖p.coeff 0‖ + ‖p.coeff n‖)) ≤
        (n : ℝ) - rotSpeed p z := hrot_dual ▸ hq_bound
    have hdiff : (n : ℝ) - ((n : ℝ) / 2 +
        (‖p.coeff 0‖ - ‖p.coeff n‖) / (2 * (‖p.coeff 0‖ + ‖p.coeff n‖))) =
        (n : ℝ) / 2 + (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) := by
      field_simp [hsum_pos.ne']; ring
    linarith
  · have hnonpos : (‖p.coeff n‖ - ‖p.coeff 0‖) / (2 * (‖p.coeff n‖ + ‖p.coeff 0‖)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq_le) (by positivity)
    linarith

/-- Comparison between the earlier weakened coefficient ratio
$(\sqrt{b} - \sqrt{a}) / (2 \sqrt{b})$ and Dubinin's sharpened ratio $(b - a) / (2 (b + a))$
for $0 \le a \le b$ with $0 < b$. -/
theorem weakened_coeff_ratio_le_coeff_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    (√b - √a) / (2 * √b) ≤ (b - a) / (2 * (b + a)) := by
  have hsqrt_b : 0 < √b := Real.sqrt_pos.mpr hb
  have hsqrt_a : 0 ≤ √a := Real.sqrt_nonneg a
  have hsqrt_le : √a ≤ √b := Real.sqrt_le_sqrt hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq_a : √a * √a = a := Real.mul_self_sqrt ha
  have hsq_b : √b * √b = b := Real.mul_self_sqrt hb.le
  nlinarith [mul_nonneg hsqrt_a (sub_nonneg.mpr hsqrt_le), mul_self_nonneg (√b - √a)]

end Papers.arxiv_2102_01376
