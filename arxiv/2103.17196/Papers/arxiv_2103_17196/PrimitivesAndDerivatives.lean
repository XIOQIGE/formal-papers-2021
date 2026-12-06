module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.GeometryAndReduction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Series Primitives, Partial Derivatives, In-Plane Limits, and Laplace Transition

Formalizes Section 1.1.1 ("Primitives") of Nail A. Gumerov and Ramani Duraiswami,
*Analytical computation of boundary integrals for the Helmholtz equation in three dimensions*,
`arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 199–328).

## Main declarations

* `Papers.arxiv_2103_17196.triangle_phase_bound`: triangle inequality phase bound
  $k |r - r_0| \le k \|\mathbf{x} - \mathbf{x}_j\|$ of Eq. `(12)`.
* `Papers.arxiv_2103_17196.norm_cexp_phase_taylor_sub_le`: complex exponential Taylor
  expansion $e^{ikr} = e^{ikr_0} \sum_{m=0}^{p-1} \frac{(ik)^m}{m!}(r - r_0)^m + O(\dots)$
  with explicit factorial remainder bound (Eq. `(13)`).
* `Papers.arxiv_2103_17196.seriesCoeffA` &
  `Papers.arxiv_2103_17196.expTaylorSum_phase_sub_eq_sum_seriesCoeffA`: binomial
  rearrangement coefficients $A_l^{(p)}$ and $a_l(\xi)$ of Eqs. `(14)`–`(15)`.
* `Papers.arxiv_2103_17196.seriesH`, `Papers.arxiv_2103_17196.seriesDxH`,
  `Papers.arxiv_2103_17196.seriesDy'H`, `Papers.arxiv_2103_17196.seriesDz'H`,
  `Papers.arxiv_2103_17196.seriesDxy'H`, `Papers.arxiv_2103_17196.seriesDy'2H`,
  `Papers.arxiv_2103_17196.seriesDz'y'H`: all seven series primitives and partial derivatives
  expressed via auxiliary functions $P, Q, R, S, T, U, V$ (Eqs. `(17)`–`(18)`).
* `Papers.arxiv_2103_17196.primitives_vanish_of_z_eq_zero`: in-plane vanishing at $z' = 0$
  (Eq. `(20)`).
* `Papers.arxiv_2103_17196.tendsto_seriesH_zero` (and six derivative companions): $k \to 0$
  Laplace equation limits of all seven primitives (Eq. `(21)`).
* `Papers.arxiv_2103_17196.erratum_H9_plus_sign_false` &
  `Papers.arxiv_2103_17196.not_tendsto_seriesH_plus_sign`: counterexample and limit refutation
  proving that the printed sign $+k_1$ in Eq. `(21)` (`BEM_Helmholtz_integrals.tex:310`) is a
  sign typo for $-k_1$.

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(12)`–`(21)` (`lines 204–323`).

## Formalization notes

In Eq. `(21)` (`BEM_Helmholtz_integrals.tex:310`), the printed formula
$H = \frac{y' k_0 + k_1}{4\pi}$ has a sign typo before $k_1$: differentiating
$H(x, y', z') = \frac{-z'}{4\pi i k}\int \frac{e^{ikr} - e^{iky'}}{x^2 + z'^2}\,dx$ as
$k \to 0$ gives $\frac{e^{ikr} - e^{iky'}}{ik} \to r - y'$, hence
$H \to \frac{-z'}{4\pi}\int \frac{r - y'}{x^2 + z'^2}\,dx = \frac{y' k_0 - k_1}{4\pi}$. We
formalize the corrected limit in `laplaceH` / `tendsto_seriesH_zero` and refute the printed
$+k_1$ formula at $(x, y', z') = (1, 1, 1)$ in `erratum_H9_plus_sign_false` and
`not_tendsto_seriesH_plus_sign`.
-/

public section

namespace Papers.arxiv_2103_17196

open Real Finset Filter Topology

/-! ### Phase bound and Taylor expansion of $e^{ikr}$ (Eqs. `(5)`–`(6)`) -/

/-- Triangle inequality phase bound $k |r - r_0| \le k \|\mathbf{x} - \mathbf{x}_j\|$
of Eq. `(5)` for $r = \|\mathbf{y} - \mathbf{x}\|$, $r_0 = \|\mathbf{y} - \mathbf{x}_j\|$, and
$k \ge 0$. -/
theorem triangle_phase_bound {k : ℝ} (hk : 0 ≤ k) (y x x_j : Vec3) :
    k * |‖y - x‖ - ‖y - x_j‖| ≤ k * ‖x - x_j‖ := by
  have htri : |‖y - x‖ - ‖y - x_j‖| ≤ ‖x - x_j‖ := by
    calc
      |‖y - x‖ - ‖y - x_j‖| ≤ ‖(y - x) - (y - x_j)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x_j - x‖ := by
        congr 1
        abel
      _ = ‖x - x_j‖ := norm_sub_rev x_j x
  exact mul_le_mul_of_nonneg_left htri hk

/-- Partial exponential Taylor sum $\sum_{m=0}^{p-1} \frac{z^m}{m!}$. -/
@[expose] noncomputable def expTaylorSum (p : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range p, z ^ m / (m.factorial : ℂ)

theorem expTaylorSum_def (p : ℕ) (z : ℂ) :
    expTaylorSum p z = ∑ m ∈ Finset.range p, z ^ m / (m.factorial : ℂ) :=
  rfl

/-- Phase factorization $e^{ikr} = e^{ikr_0} e^{ik(r - r_0)}$ of Eq. `(6)`. -/
theorem cexp_phase_split (k r r₀ : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((r - r₀ : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Complex exponential Taylor remainder bound of Eq. `(6)`: whenever
$|k||r - r_0| / (p + 1) \le 1/2$,
$\left\|e^{ikr} - e^{ikr_0}\sum_{m=0}^{p-1}\frac{(ik)^m}{m!}(r - r_0)^m\right\| \le
2 \frac{(|k||r - r_0|)^p}{p!}$. -/
theorem norm_cexp_phase_taylor_sub_le (p : ℕ) (k r r₀ : ℝ)
    (hsmall : |k| * |r - r₀| / (p.succ : ℝ) ≤ 1 / 2) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
          expTaylorSum p (Complex.I * (k : ℂ) * ((r - r₀ : ℝ) : ℂ))‖ ≤
      (|k| * |r - r₀|) ^ p / (p.factorial : ℝ) * 2 := by
  let z : ℂ := Complex.I * (k : ℂ) * ((r - r₀ : ℝ) : ℂ)
  have hz_norm : ‖z‖ = |k| * |r - r₀| := by
    dsimp only [z]
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  have hunit : ‖Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ))‖ = 1 := by
    have hre : (Complex.I * (k : ℂ) * (r₀ : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [cexp_phase_split k r r₀, ← mul_sub, norm_mul, hunit, one_mul]
  have hb := Complex.exp_bound' (x := z) (n := p) (by rwa [hz_norm])
  rwa [hz_norm] at hb

/-! ### Binomial rearrangement and series coefficients $A_l^{(p)}$ (Eqs. `(H4.3)`–`(H4.4)`) -/

/-- Truncated exponential series $a_l(\xi) = \sum_{m=0}^{l-1} \frac{\xi^m}{m!}$
of Eq. `(H4.4)`. -/
@[expose] noncomputable def expTruncAux (l : ℕ) (ξ : ℂ) : ℂ :=
  ∑ m ∈ Finset.range l, ξ ^ m / (m.factorial : ℂ)

theorem expTruncAux_def (l : ℕ) (ξ : ℂ) :
    expTruncAux l ξ = ∑ m ∈ Finset.range l, ξ ^ m / (m.factorial : ℂ) :=
  rfl

@[simp]
theorem expTruncAux_zero (ξ : ℂ) : expTruncAux 0 ξ = 0 := by
  simp [expTruncAux]

@[simp]
theorem expTruncAux_one (ξ : ℂ) : expTruncAux 1 ξ = 1 := by
  simp [expTruncAux]

theorem expTruncAux_two (ξ : ℂ) : expTruncAux 2 ξ = 1 + ξ := by
  simp [expTruncAux, Finset.sum_range_succ]

theorem expTruncAux_three (ξ : ℂ) : expTruncAux 3 ξ = 1 + ξ + ξ ^ 2 / 2 := by
  simp [expTruncAux, Finset.sum_range_succ, Nat.factorial]

/-- Series expansion coefficients
$A_l^{(p)} = \frac{(ik)^l}{l!} a_{p-l}(-ikr_0)$ of Eq. `(H4.4)`. -/
@[expose] noncomputable def seriesCoeffA (p l : ℕ) (k r₀ : ℝ) : ℂ :=
  ((Complex.I * (k : ℂ)) ^ l / (l.factorial : ℂ)) *
    expTruncAux (p - l) (-Complex.I * (k : ℂ) * (r₀ : ℂ))

theorem seriesCoeffA_def (p l : ℕ) (k r₀ : ℝ) :
    seriesCoeffA p l k r₀ =
      ((Complex.I * (k : ℂ)) ^ l / (l.factorial : ℂ)) *
        expTruncAux (p - l) (-Complex.I * (k : ℂ) * (r₀ : ℂ)) :=
  rfl

/-- Exact binomial rearrangement identity linking Eq. `(6)` to Eqs. `(H4.3)`–`(H4.4)`:
$\sum_{m=0}^{p-1} \frac{(ik)^m}{m!} (r - r_0)^m = \sum_{l=0}^{p-1} A_l^{(p)} r^l$. -/
theorem expTaylorSum_phase_sub_eq_sum_seriesCoeffA (p : ℕ) (k r r₀ : ℝ) :
    expTaylorSum p (Complex.I * (k : ℂ) * ((r - r₀ : ℝ) : ℂ)) =
      ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (r : ℂ) ^ l := by
  let ik : ℂ := Complex.I * (k : ℂ)
  have hterm : ∀ m ∈ Finset.range p,
      (ik * ((r - r₀ : ℝ) : ℂ)) ^ m / (m.factorial : ℂ) =
        ∑ l ∈ Finset.range (m + 1),
          ((ik ^ l / (l.factorial : ℂ)) * (r : ℂ) ^ l) *
            ((-ik * (r₀ : ℂ)) ^ (m - l) / ((m - l).factorial : ℂ)) := by
    intro m _
    have hsub : ((r - r₀ : ℝ) : ℂ) = (r : ℂ) + (-(r₀ : ℂ)) := by
      push_cast
      ring
    rw [mul_pow, hsub, add_pow, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun l hl ↦ ?_)
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hfac : (m.factorial : ℂ) =
        (m.choose l : ℂ) * (l.factorial : ℂ) * ((m - l).factorial : ℂ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hlm).symm
    have hpow1 : ik ^ m = ik ^ l * ik ^ (m - l) := by
      rw [← pow_add, Nat.add_sub_of_le hlm]
    have hpow2 : (-(r₀ : ℂ)) ^ (m - l) * ik ^ (m - l) = (-ik * (r₀ : ℂ)) ^ (m - l) := by
      rw [← mul_pow]
      ring_nf
    rw [hfac, hpow1]
    have hch_ne : (m.choose l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlm).ne'
    have hl_ne : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hml_ne : ((m - l).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - l))
    calc
      ik ^ l * ik ^ (m - l) * ((r : ℂ) ^ l * (-(r₀ : ℂ)) ^ (m - l) * (m.choose l : ℂ)) /
          ((m.choose l : ℂ) * (l.factorial : ℂ) * ((m - l).factorial : ℂ)) =
        ((ik ^ l / (l.factorial : ℂ)) * (r : ℂ) ^ l) *
          (((-(r₀ : ℂ)) ^ (m - l) * ik ^ (m - l)) / ((m - l).factorial : ℂ)) := by
        field_simp
      _ = ((ik ^ l / (l.factorial : ℂ)) * (r : ℂ) ^ l) *
          ((-ik * (r₀ : ℂ)) ^ (m - l) / ((m - l).factorial : ℂ)) := by
        rw [hpow2]
  have h1 : expTaylorSum p (ik * ((r - r₀ : ℝ) : ℂ)) =
      ∑ m ∈ Finset.range p, ∑ l ∈ Finset.range (m + 1),
        ((ik ^ l / (l.factorial : ℂ)) * (r : ℂ) ^ l) *
          ((-ik * (r₀ : ℂ)) ^ (m - l) / ((m - l).factorial : ℂ)) :=
    Finset.sum_congr rfl hterm
  rw [h1, Finset.sum_sigma']
  have h2 :
      ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (r : ℂ) ^ l =
        ∑ l ∈ Finset.range p, ∑ j ∈ Finset.range (p - l),
          ((ik ^ l / (l.factorial : ℂ)) * (r : ℂ) ^ l) *
            ((-ik * (r₀ : ℂ)) ^ j / (j.factorial : ℂ)) := by
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    simp only [seriesCoeffA, expTruncAux, ik, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    ring
  rw [h2, Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (x : Σ _ : ℕ, ℕ) _ ↦ (⟨x.2, x.1 - x.2⟩ : Σ _ : ℕ, ℕ))
    (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun y hy ↦ ?_)
    (fun x _ ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    injection heq with h2' h1'
    have heq1 : x₁.1 = x₂.1 := by omega
    exact Sigma.ext heq1 (heq_of_eq h2')
  · simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp
  · rfl

/-- Series approximation to $H(x, y', z')$ in Eq. `(H4.3)`:
$H(x, y', z') = \frac{1}{4\pi i k}\left[e^{iky'} k_0(x; y', z') -
e^{ikr_0} \sum_{l=0}^{p-1} A_l^{(p)} k_l(x; y', z')\right]$. -/
@[expose] noncomputable def seriesPrimitiveH (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
    (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) * (integralK 0 x y' z' : ℂ) -
      Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ))

theorem seriesPrimitiveH_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesPrimitiveH p k x y' z' r₀ =
      (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) * (integralK 0 x y' z' : ℂ) -
          Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
            ∑ l ∈ Finset.range p,
              seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ)) :=
  rfl

/-! ### Auxiliary functions $P, Q, R, S, T, U, V$ and all seven primitives
(Eqs. `(H4.6)`–`(H4.7)`) -/

/-- Auxiliary function $P(x, y', z') = \frac{1}{4\pi(x^2 + z'^2)}
\left(\frac{y'}{r} e^{ikr} - e^{iky'}\right)$ of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxP (k x y' z' : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ))) * (1 / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
    (((y' : ℂ) / (r3D x y' z' : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (r3D x y' z' : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)))

theorem auxP_def (k x y' z' : ℝ) :
    auxP k x y' z' =
      (1 / (4 * (Real.pi : ℂ))) * (1 / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
        (((y' : ℂ) / (r3D x y' z' : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (r3D x y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) :=
  rfl

/-- Auxiliary function $Q(x, y', z') = \frac{1}{4\pi} e^{ikr_0} \sum_{l=0}^{p-1} A_l^{(p)}
\left(i k\, i_{l-2}(x; \sqrt{y'^2 + z'^2}) - i_{l-3}(x; \sqrt{y'^2 + z'^2})\right)$
of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxQ (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
    ∑ l ∈ Finset.range p,
      seriesCoeffA p l k r₀ *
        (Complex.I * (k : ℂ) *
            (integralI ((l : ℤ) - 2) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) -
          (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))

theorem auxQ_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    auxQ p k x y' z' r₀ =
      (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p,
          seriesCoeffA p l k r₀ *
            (Complex.I * (k : ℂ) *
                (integralI ((l : ℤ) - 2) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) -
              (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)) :=
  rfl

/-- Auxiliary function $R(x, y', z') = \frac{1}{4\pi} e^{iky'} k_0(x; y', z')$
of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxR (k x y' z' : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) *
    (integralK 0 x y' z' : ℂ)

theorem auxR_def (k x y' z' : ℝ) :
    auxR k x y' z' =
      (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) *
        (integralK 0 x y' z' : ℂ) :=
  rfl

/-- Auxiliary function $S(x, y', z') = \frac{1}{4\pi} e^{ikr_0} \sum_{l=0}^{p-1}
A_l^{(p)} k_l(x; y', z')$ of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxS (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
    ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ)

theorem auxS_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    auxS p k x y' z' r₀ =
      (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ) :=
  rfl

/-- Auxiliary function $T(x, y', z') = \frac{1}{4\pi i k}
\frac{e^{ikr} - e^{iky'}}{x^2 + z'^2}$ of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxT (k x y' z' : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
    ((Complex.exp (Complex.I * (k : ℂ) * (r3D x y' z' : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
      ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2))

theorem auxT_def (k x y' z' : ℝ) :
    auxT k x y' z' =
      (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        ((Complex.exp (Complex.I * (k : ℂ) * (r3D x y' z' : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
          ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) :=
  rfl

/-- Auxiliary function $U(x, y', z') = \frac{1}{4\pi} e^{ikr_0} \sum_{l=0}^{p-1}
A_l^{(p)} i_{l-1}(x; \sqrt{y'^2 + z'^2})$ of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxU (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
    ∑ l ∈ Finset.range p,
      seriesCoeffA p l k r₀ *
        (integralI ((l : ℤ) - 1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)

theorem auxU_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    auxU p k x y' z' r₀ =
      (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p,
          seriesCoeffA p l k r₀ *
            (integralI ((l : ℤ) - 1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) :=
  rfl

/-- Auxiliary function $V(x, y', z') = \frac{y'}{4\pi} e^{ikr_0} \sum_{l=0}^{p-1}
A_l^{(p)} k_{l-1}(x; y', z')$ of Eq. `(H4.7)`. -/
@[expose] noncomputable def auxV (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  ((y' : ℂ) / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
    ∑ l ∈ Finset.range p,
      seriesCoeffA p l k r₀ * (integralK ((l : ℤ) - 1) x y' z' : ℂ)

theorem auxV_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    auxV p k x y' z' r₀ =
      ((y' : ℂ) / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p,
          seriesCoeffA p l k r₀ * (integralK ((l : ℤ) - 1) x y' z' : ℂ) :=
  rfl

/-- Primitive $H = \frac{1}{ik}(R - S)$ of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesH (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (1 / (Complex.I * (k : ℂ))) * (auxR k x y' z' - auxS p k x y' z' r₀)

theorem seriesH_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesH p k x y' z' r₀ =
      (1 / (Complex.I * (k : ℂ))) * (auxR k x y' z' - auxS p k x y' z' r₀) :=
  rfl

/-- First derivative $\frac{\partial H}{\partial x} = -z' T$ of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesDxH (k x y' z' : ℝ) : ℂ :=
  -(z' : ℂ) * auxT k x y' z'

theorem seriesDxH_def (k x y' z' : ℝ) :
    seriesDxH k x y' z' = -(z' : ℂ) * auxT k x y' z' :=
  rfl

/-- First derivative $\frac{\partial H}{\partial y'} = R - V$ of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesDy'H (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  auxR k x y' z' - auxV p k x y' z' r₀

theorem seriesDy'H_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesDy'H p k x y' z' r₀ = auxR k x y' z' - auxV p k x y' z' r₀ :=
  rfl

/-- First derivative $\frac{\partial H}{\partial z'} = x T - U$ of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesDz'H (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (x : ℂ) * auxT k x y' z' - auxU p k x y' z' r₀

theorem seriesDz'H_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesDz'H p k x y' z' r₀ = (x : ℂ) * auxT k x y' z' - auxU p k x y' z' r₀ :=
  rfl

/-- Second derivative $\frac{\partial^2 H}{\partial x \partial y'} = -z' P$ of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesDxy'H (k x y' z' : ℝ) : ℂ :=
  -(z' : ℂ) * auxP k x y' z'

theorem seriesDxy'H_def (k x y' z' : ℝ) :
    seriesDxy'H k x y' z' = -(z' : ℂ) * auxP k x y' z' :=
  rfl

/-- Second derivative $\frac{\partial^2 H}{\partial y'^2} = -k^2 H + z' Q$ of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesDy'2H (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  -((k : ℂ) ^ 2) * seriesH p k x y' z' r₀ + (z' : ℂ) * auxQ p k x y' z' r₀

theorem seriesDy'2H_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesDy'2H p k x y' z' r₀ =
      -((k : ℂ) ^ 2) * seriesH p k x y' z' r₀ + (z' : ℂ) * auxQ p k x y' z' r₀ :=
  rfl

/-- Second derivative $\frac{\partial^2 H}{\partial z' \partial y'} = x P - y' Q$
of Eq. `(H4.6)`. -/
@[expose] noncomputable def seriesDz'y'H (p : ℕ) (k x y' z' r₀ : ℝ) : ℂ :=
  (x : ℂ) * auxP k x y' z' - (y' : ℂ) * auxQ p k x y' z' r₀

theorem seriesDz'y'H_def (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesDz'y'H p k x y' z' r₀ = (x : ℂ) * auxP k x y' z' - (y' : ℂ) * auxQ p k x y' z' r₀ :=
  rfl

/-- Equivalence of `seriesH` (Eq. `(H4.6)`) and `seriesPrimitiveH` (Eq. `(H4.3)`). -/
theorem seriesH_eq_seriesPrimitiveH (p : ℕ) (k x y' z' r₀ : ℝ) :
    seriesH p k x y' z' r₀ = seriesPrimitiveH p k x y' z' r₀ := by
  simp only [seriesH, auxR, auxS, seriesPrimitiveH]
  ring

/-- Exact $x$-derivative of `seriesPrimitiveH` (Eq. `(H4.3)`) for $z' \ne 0$:
differentiating $H$ with respect to $x$ produces the $p$-term Taylor approximation to
$-z' T$ (lines 241–243 and Eq. `(H4.6)`). -/
theorem hasDerivAt_seriesPrimitiveH_x (p : ℕ) (k x y' z' r₀ : ℝ) {hz : z' ≠ 0} :
    HasDerivAt (fun t : ℝ ↦ seriesPrimitiveH p k t y' z' r₀)
      ((1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) *
            (((z' * r3D x y' z' ^ (0 : ℤ) / (x ^ 2 + z' ^ 2) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
            ∑ l ∈ Finset.range p,
              seriesCoeffA p l k r₀ *
                (((z' * r3D x y' z' ^ (l : ℤ) / (x ^ 2 + z' ^ 2) : ℝ) : ℂ)))) x := by
  have hk0 : HasDerivAt (fun t : ℝ ↦ (integralK 0 t y' z' : ℂ))
      (((z' * r3D x y' z' ^ (0 : ℤ) / (x ^ 2 + z' ^ 2) : ℝ) : ℂ)) x :=
    (hasDerivAt_integralK 0 x y' hz).ofReal_comp
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) t y' z' : ℂ))
      (∑ l ∈ Finset.range p,
        seriesCoeffA p l k r₀ *
          (((z' * r3D x y' z' ^ (l : ℤ) / (x ^ 2 + z' ^ 2) : ℝ) : ℂ))) x := by
    refine HasDerivAt.fun_sum (fun l _ ↦ ?_)
    exact ((hasDerivAt_integralK (l : ℤ) x y' hz).ofReal_comp).const_mul (seriesCoeffA p l k r₀)
  exact (((hk0.const_mul _).sub (hsum.const_mul _)).const_mul _)

/-- Substituting the exact phase $e^{ikr}$ for its $p$-term Taylor expansion in
$\frac{\partial H}{\partial x}$ yields $-z' T$ (Eq. `(H4.6)`). -/
theorem seriesDxH_eq_of_exact_phase (p : ℕ) (k x y' z' r₀ : ℝ) :
    (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
      (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) *
          (((z' * r3D x y' z' ^ (0 : ℤ) / (x ^ 2 + z' ^ 2) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
          ((z' : ℂ) / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
            expTaylorSum p (Complex.I * (k : ℂ) * ((r3D x y' z' - r₀ : ℝ) : ℂ)) -
        (Complex.exp (Complex.I * (k : ℂ) * (r3D x y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
            expTaylorSum p (Complex.I * (k : ℂ) * ((r3D x y' z' - r₀ : ℝ) : ℂ))) *
          ((z' : ℂ) / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2))) =
      seriesDxH k x y' z' := by
  simp only [seriesDxH, auxT, zpow_zero, mul_one]
  push_cast
  ring

/-! ### In-plane vanishing when $z' = 0$ (Eq. `(H4.9)`) -/

@[simp]
theorem auxR_zero_z (k x y' : ℝ) : auxR k x y' 0 = 0 := by
  simp [auxR]

@[simp]
theorem auxS_zero_z (p : ℕ) (k x y' r₀ : ℝ) : auxS p k x y' 0 r₀ = 0 := by
  simp [auxS]

@[simp]
theorem auxV_zero_z (p : ℕ) (k x y' r₀ : ℝ) : auxV p k x y' 0 r₀ = 0 := by
  simp [auxV]

/-- In-plane vanishing Eq. `(H4.9)` when $z' = 0$:
$H = \frac{\partial H}{\partial x} = \frac{\partial H}{\partial y'} =
\frac{\partial^2 H}{\partial x \partial y'} = \frac{\partial^2 H}{\partial y'^2} = 0$. -/
theorem primitives_vanish_of_z_eq_zero (p : ℕ) (k x y' r₀ : ℝ) :
    seriesH p k x y' 0 r₀ = 0 ∧
      seriesDxH k x y' 0 = 0 ∧
      seriesDy'H p k x y' 0 r₀ = 0 ∧
      seriesDxy'H k x y' 0 = 0 ∧
      seriesDy'2H p k x y' 0 r₀ = 0 := by
  simp [seriesH, seriesDxH, seriesDy'H, seriesDxy'H, seriesDy'2H]

/-! ### Laplace equation limit $k \to 0$ (Eq. `(H9)`) and Eq. `(H9)` sign erratum -/

/-- Corrected Laplace limit ($k \to 0$) of $H(x, y', z')$ in Eq. `(H9)`:
$H_{\mathrm{Lap}} = \frac{y' k_0 - k_1}{4\pi}$ (correcting the printed sign $+k_1$ on line 310). -/
@[expose] noncomputable def laplaceH (x y' z' : ℝ) : ℝ :=
  (y' * integralK 0 x y' z' - integralK 1 x y' z') / (4 * Real.pi)

theorem laplaceH_def (x y' z' : ℝ) :
    laplaceH x y' z' = (y' * integralK 0 x y' z' - integralK 1 x y' z') / (4 * Real.pi) :=
  rfl

/-- Laplace limit ($k \to 0$) of $\frac{\partial H}{\partial x}$ in Eq. `(H9)`:
$-\frac{z'}{4\pi} \frac{r - y'}{x^2 + z'^2}$. -/
@[expose] noncomputable def laplaceDxH (x y' z' : ℝ) : ℝ :=
  -(z' / (4 * Real.pi)) * ((r3D x y' z' - y') / (x ^ 2 + z' ^ 2))

theorem laplaceDxH_def (x y' z' : ℝ) :
    laplaceDxH x y' z' = -(z' / (4 * Real.pi)) * ((r3D x y' z' - y') / (x ^ 2 + z' ^ 2)) :=
  rfl

/-- Laplace limit ($k \to 0$) of $\frac{\partial H}{\partial y'}$ in Eq. `(H9)`:
$\frac{k_0 - y' k_{-1}}{4\pi}$. -/
@[expose] noncomputable def laplaceDy'H (x y' z' : ℝ) : ℝ :=
  (integralK 0 x y' z' - y' * integralK (-1) x y' z') / (4 * Real.pi)

theorem laplaceDy'H_def (x y' z' : ℝ) :
    laplaceDy'H x y' z' = (integralK 0 x y' z' - y' * integralK (-1) x y' z') / (4 * Real.pi) :=
  rfl

/-- Laplace limit ($k \to 0$) of $\frac{\partial H}{\partial z'}$ in Eq. `(H9)`:
$\frac{x}{4\pi}\frac{r - y'}{x^2 + z'^2} - \frac{i_{-1}}{4\pi}$. -/
@[expose] noncomputable def laplaceDz'H (x y' z' : ℝ) : ℝ :=
  (x / (4 * Real.pi)) * ((r3D x y' z' - y') / (x ^ 2 + z' ^ 2)) -
    integralI (-1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) / (4 * Real.pi)

theorem laplaceDz'H_def (x y' z' : ℝ) :
    laplaceDz'H x y' z' =
      (x / (4 * Real.pi)) * ((r3D x y' z' - y') / (x ^ 2 + z' ^ 2)) -
        integralI (-1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) / (4 * Real.pi) :=
  rfl

/-- Laplace limit ($k \to 0$) of $\frac{\partial^2 H}{\partial x \partial y'}$ in Eq. `(H9)`:
$-\frac{z'}{4\pi} \frac{1}{x^2 + z'^2}\left(\frac{y'}{r} - 1\right)$. -/
@[expose] noncomputable def laplaceDxy'H (x y' z' : ℝ) : ℝ :=
  -(z' / (4 * Real.pi)) * (1 / (x ^ 2 + z' ^ 2)) * (y' / r3D x y' z' - 1)

theorem laplaceDxy'H_def (x y' z' : ℝ) :
    laplaceDxy'H x y' z' =
      -(z' / (4 * Real.pi)) * (1 / (x ^ 2 + z' ^ 2)) * (y' / r3D x y' z' - 1) :=
  rfl

/-- Laplace limit ($k \to 0$) of $\frac{\partial^2 H}{\partial y'^2}$ in Eq. `(H9)`:
$-\frac{z' i_{-3}}{4\pi}$. -/
@[expose] noncomputable def laplaceDy'2H (x y' z' : ℝ) : ℝ :=
  -(z' * integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2))) / (4 * Real.pi)

theorem laplaceDy'2H_def (x y' z' : ℝ) :
    laplaceDy'2H x y' z' =
      -(z' * integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2))) / (4 * Real.pi) :=
  rfl

/-- Laplace limit ($k \to 0$) of $\frac{\partial^2 H}{\partial z' \partial y'}$ in Eq. `(H9)`:
$\frac{x}{4\pi}\frac{1}{x^2 + z'^2}\left(\frac{y'}{r} - 1\right) + \frac{y' i_{-3}}{4\pi}$. -/
@[expose] noncomputable def laplaceDz'y'H (x y' z' : ℝ) : ℝ :=
  (x / (4 * Real.pi)) * (1 / (x ^ 2 + z' ^ 2)) * (y' / r3D x y' z' - 1) +
    (y' * integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2))) / (4 * Real.pi)

theorem laplaceDz'y'H_def (x y' z' : ℝ) :
    laplaceDz'y'H x y' z' =
      (x / (4 * Real.pi)) * (1 / (x ^ 2 + z' ^ 2)) * (y' / r3D x y' z' - 1) +
        (y' * integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2))) / (4 * Real.pi) :=
  rfl

private theorem tendsto_nhdsWithin_zero_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto f (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem tendsto_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (l : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (l i))) :
    Tendsto (fun k : ℝ ↦ ∑ i ∈ s, f i k) (nhdsWithin 0 ({0}ᶜ : Set ℝ))
      (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem sum_range_ite_zero_eq {p : ℕ} (hp : 1 ≤ p) (f : ℕ → ℂ) :
    (∑ l ∈ Finset.range p, (if l = 0 then (1 : ℂ) else 0) * f l) = f 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl0
    simp [hl0]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hp) hnot

private theorem tendsto_cexp_I_mul_zero (r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hcont : Continuous (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ))) := by
    fun_prop
  simpa using tendsto_nhdsWithin_zero_of_continuous hcont

private theorem tendsto_auxR_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ auxR k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ))) := by
  have hcont : Continuous (fun k : ℝ ↦ auxR k x y' z') := by
    unfold auxR
    fun_prop
  simpa [auxR] using tendsto_nhdsWithin_zero_of_continuous hcont

/-- Slope limit $\lim_{k \to 0} \frac{e^{ikr} - e^{iky'}}{i k} = r - y'$. -/
theorem tendsto_cexp_sub_cexp_div_I_mul (r y' : ℝ) :
    Tendsto
      (fun k : ℝ ↦
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
          (Complex.I * (k : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((r : ℂ) - (y' : ℂ))) := by
  let f : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))
  have hf_deriv : HasDerivAt f (Complex.I * ((r : ℂ) - (y' : ℂ))) 0 := by
    have h1 : HasDerivAt (fun k : ℝ ↦ Complex.I * (k : ℂ) * (r : ℂ)) (Complex.I * (r : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).mul_const (r : ℂ)
    have h2 : HasDerivAt (fun k : ℝ ↦ Complex.I * (k : ℂ) * (y' : ℂ)) (Complex.I * (y' : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).mul_const (y' : ℂ)
    have hsub := h1.cexp.fun_sub h2.cexp
    simpa [f, mul_sub] using hsub
  have hslope := hf_deriv.tendsto_slope_zero
  have hf0 : f 0 = 0 := by simp [f]
  have hmul := hslope.const_mul Complex.I⁻¹
  have heq : (fun k : ℝ ↦ Complex.I⁻¹ * (k⁻¹ • (f (0 + k) - f 0))) =
      fun k : ℝ ↦ f k / (Complex.I * (k : ℂ)) := by
    ext k
    rw [zero_add, hf0, sub_zero, Complex.real_smul, div_eq_mul_inv, mul_inv]
    push_cast
    ring
  rw [heq] at hmul
  have hlim : Complex.I⁻¹ * (Complex.I * ((r : ℂ) - (y' : ℂ))) = (r : ℂ) - (y' : ℂ) :=
    inv_mul_cancel_left₀ Complex.I_ne_zero _
  rwa [hlim] at hmul

/-- Limit $\lim_{k \to 0} T(x, y', z') = \frac{1}{4\pi} \frac{r - y'}{x^2 + z'^2}$. -/
theorem tendsto_auxT_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ auxT k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (4 * (Real.pi : ℂ))) *
        (((r3D x y' z' : ℂ) - (y' : ℂ)) / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)))) := by
  have h1 := (tendsto_cexp_sub_cexp_div_I_mul (r3D x y' z') y').div_const
    ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  have h2 := h1.const_mul (1 / (4 * (Real.pi : ℂ)))
  have heq :
      (fun k : ℝ ↦
        (1 / (4 * (Real.pi : ℂ))) *
          (((Complex.exp (Complex.I * (k : ℂ) * (r3D x y' z' : ℂ)) -
                Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
              (Complex.I * (k : ℂ))) /
            ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2))) =
      fun k : ℝ ↦ auxT k x y' z' := by
    ext k
    simp only [auxT]
    ring
  rwa [heq] at h2

/-- Limit $\lim_{k \to 0} P(x, y', z') =
\frac{1}{4\pi(x^2 + z'^2)}\left(\frac{y'}{r} - 1\right)$. -/
theorem tendsto_auxP_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ auxP k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (4 * (Real.pi : ℂ))) * (1 / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
        ((y' : ℂ) / (r3D x y' z' : ℂ) - 1))) := by
  have hcont : Continuous (fun k : ℝ ↦ auxP k x y' z') := by
    unfold auxP
    fun_prop
  have h0 := tendsto_nhdsWithin_zero_of_continuous hcont
  simpa [auxP] using h0

/-- Laplace limit of $\frac{\partial H}{\partial x}$ as $k \to 0$ (Eq. `(H9)`). -/
theorem tendsto_seriesDxH_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesDxH k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDxH x y' z' : ℂ)) := by
  have h1 := (tendsto_auxT_zero x y' z').const_mul (-(z' : ℂ))
  have heq : (-(z' : ℂ)) * ((1 / (4 * (Real.pi : ℂ))) *
      (((r3D x y' z' : ℂ) - (y' : ℂ)) / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2))) =
      (laplaceDxH x y' z' : ℂ) := by
    simp only [laplaceDxH]
    push_cast
    ring
  rwa [heq] at h1

/-- Laplace limit of $\frac{\partial^2 H}{\partial x \partial y'}$ as $k \to 0$ (Eq. `(H9)`). -/
theorem tendsto_seriesDxy'H_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesDxy'H k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDxy'H x y' z' : ℂ)) := by
  have h1 := (tendsto_auxP_zero x y' z').const_mul (-(z' : ℂ))
  have heq : (-(z' : ℂ)) * ((1 / (4 * (Real.pi : ℂ))) * (1 / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
      ((y' : ℂ) / (r3D x y' z' : ℂ) - 1)) = (laplaceDxy'H x y' z' : ℂ) := by
    simp only [laplaceDxy'H]
    push_cast
    ring
  rwa [heq] at h1

/-- Continuity of $k \mapsto A_l^{(p)}(k)$ and value at $k = 0$: $A_0^{(p)}(0) = 1$ for $p \ge 1$
and $A_l^{(p)}(0) = 0$ for $l \ge 1$. -/
theorem tendsto_seriesCoeffA_zero (p l : ℕ) (hp : 1 ≤ p) (r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesCoeffA p l k r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (if l = 0 then 1 else 0)) := by
  have hcont : Continuous (fun k : ℝ ↦ seriesCoeffA p l k r₀) := by
    unfold seriesCoeffA expTruncAux
    fun_prop
  have h0 := tendsto_nhdsWithin_zero_of_continuous hcont
  rcases l with _ | l'
  · have hp0 : p - 0 = p := Nat.sub_zero p
    have hval : seriesCoeffA p 0 0 r₀ = 1 := by
      simp only [seriesCoeffA, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        hp0, Complex.ofReal_zero, mul_zero, zero_mul]
      rcases p with _ | p'
      · omega
      · simp [expTruncAux, Finset.sum_range_succ']
    simpa [hval] using h0
  · have hval : seriesCoeffA p (l' + 1) 0 r₀ = 0 := by
      simp [seriesCoeffA]
    simpa [hval] using h0

/-- Laplace limit of $\frac{\partial H}{\partial y'}$ as $k \to 0$ for $p \ge 1$ (Eq. `(H9)`). -/
theorem tendsto_seriesDy'H_zero {p : ℕ} (hp : 1 ≤ p) (x y' z' r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesDy'H p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDy'H x y' z' : ℂ)) := by
  have hsum : Tendsto
      (fun k : ℝ ↦
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK ((l : ℤ) - 1) x y' z' : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ l ∈ Finset.range p, (if l = 0 then (1 : ℂ) else 0) *
        (integralK ((l : ℤ) - 1) x y' z' : ℂ))) :=
    tendsto_finset_sum_c _ _ _ (fun l _ ↦ (tendsto_seriesCoeffA_zero p l hp r₀).mul_const _)
  rw [sum_range_ite_zero_eq hp (fun l ↦ (integralK ((l : ℤ) - 1) x y' z' : ℂ))] at hsum
  simp only [Nat.cast_zero, zero_sub] at hsum
  have hV : Tendsto (fun k : ℝ ↦ auxV p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (((y' : ℂ) / (4 * (Real.pi : ℂ))) * 1 * (integralK (-1) x y' z' : ℂ))) :=
    ((tendsto_cexp_I_mul_zero r₀).const_mul _).mul hsum
  have htot := (tendsto_auxR_zero x y' z').sub hV
  have heq :
      (1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ) -
        ((y' : ℂ) / (4 * (Real.pi : ℂ))) * 1 * (integralK (-1) x y' z' : ℂ) =
      (laplaceDy'H x y' z' : ℂ) := by
    simp only [laplaceDy'H]
    push_cast
    ring
  rwa [heq] at htot

/-- Laplace limit of $\frac{\partial H}{\partial z'}$ as $k \to 0$ for $p \ge 1$ (Eq. `(H9)`). -/
theorem tendsto_seriesDz'H_zero {p : ℕ} (hp : 1 ≤ p) (x y' z' r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesDz'H p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDz'H x y' z' : ℂ)) := by
  have hsum : Tendsto
      (fun k : ℝ ↦ ∑ l ∈ Finset.range p,
        seriesCoeffA p l k r₀ * (integralI ((l : ℤ) - 1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ l ∈ Finset.range p, (if l = 0 then (1 : ℂ) else 0) *
        (integralI ((l : ℤ) - 1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))) :=
    tendsto_finset_sum_c _ _ _ (fun l _ ↦ (tendsto_seriesCoeffA_zero p l hp r₀).mul_const _)
  rw [sum_range_ite_zero_eq hp
    (fun l ↦ (integralI ((l : ℤ) - 1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))] at hsum
  simp only [Nat.cast_zero, zero_sub] at hsum
  have hU : Tendsto (fun k : ℝ ↦ auxU p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (4 * (Real.pi : ℂ))) * 1 *
        (integralI (-1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))) :=
    ((tendsto_cexp_I_mul_zero r₀).const_mul _).mul hsum
  have htot := ((tendsto_auxT_zero x y' z').const_mul (x : ℂ)).sub hU
  have heq :
      (x : ℂ) * ((1 / (4 * (Real.pi : ℂ))) *
          (((r3D x y' z' : ℂ) - (y' : ℂ)) / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2))) -
        (1 / (4 * (Real.pi : ℂ))) * 1 *
          (integralI (-1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) =
      (laplaceDz'H x y' z' : ℂ) := by
    simp only [laplaceDz'H]
    push_cast
    ring
  rwa [heq] at htot

/-- Limit $\lim_{k \to 0} Q(x, y', z') = -\frac{i_{-3}}{4\pi}$ for $p \ge 1$. -/
theorem tendsto_auxQ_zero {p : ℕ} (hp : 1 ≤ p) (x y' z' r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ auxQ p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (4 * (Real.pi : ℂ))) *
        (-(integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)))) := by
  have hsum : Tendsto
      (fun k : ℝ ↦ ∑ l ∈ Finset.range p,
        seriesCoeffA p l k r₀ *
          (Complex.I * (k : ℂ) *
              (integralI ((l : ℤ) - 2) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) -
            (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ l ∈ Finset.range p, (if l = 0 then (1 : ℂ) else 0) *
        (0 - (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)))) := by
    refine tendsto_finset_sum_c _ _ _ (fun l _ ↦ ?_)
    have h1 := tendsto_seriesCoeffA_zero p l hp r₀
    have h2 : Tendsto
        (fun k : ℝ ↦
          Complex.I * (k : ℂ) *
              (integralI ((l : ℤ) - 2) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) -
            (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))
        (nhdsWithin 0 {0}ᶜ)
        (nhds (0 - (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))) := by
      have hcont : Continuous
          (fun k : ℝ ↦
            Complex.I * (k : ℂ) *
                (integralI ((l : ℤ) - 2) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) -
              (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)) := by
        fun_prop
      simpa using tendsto_nhdsWithin_zero_of_continuous hcont
    exact h1.mul h2
  rw [sum_range_ite_zero_eq hp
    (fun l ↦ (0 - (integralI ((l : ℤ) - 3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ)))] at hsum
  simp only [Nat.cast_zero, zero_sub] at hsum
  have hQ := ((tendsto_cexp_I_mul_zero r₀).const_mul (1 / (4 * (Real.pi : ℂ)))).mul hsum
  rw [mul_one] at hQ
  exact hQ

/-- Laplace limit of $\frac{\partial^2 H}{\partial z' \partial y'}$ as $k \to 0$ for $p \ge 1$
(Eq. `(H9)`). -/
theorem tendsto_seriesDz'y'H_zero {p : ℕ} (hp : 1 ≤ p) (x y' z' r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesDz'y'H p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDz'y'H x y' z' : ℂ)) := by
  have h1 := ((tendsto_auxP_zero x y' z').const_mul (x : ℂ)).sub
    ((tendsto_auxQ_zero hp x y' z' r₀).const_mul (y' : ℂ))
  have heq :
      (x : ℂ) * ((1 / (4 * (Real.pi : ℂ))) * (1 / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
          ((y' : ℂ) / (r3D x y' z' : ℂ) - 1)) -
        (y' : ℂ) * ((1 / (4 * (Real.pi : ℂ))) *
          (-(integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))) =
      (laplaceDz'y'H x y' z' : ℂ) := by
    simp only [laplaceDz'y'H]
    push_cast
    ring
  rwa [heq] at h1

/-- Laplace limit of $\frac{\partial^2 H}{\partial y'^2}$ as $k \to 0$ for $p \ge 1$
(Eq. `(H9)`). -/
theorem tendsto_seriesDy'2H_zero {p : ℕ} (hp : 1 ≤ p) (x y' z' r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesDy'2H p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDy'2H x y' z' : ℂ)) := by
  have hk2H : Tendsto (fun k : ℝ ↦ -((k : ℂ) ^ 2) * seriesH p k x y' z' r₀)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have heq : (fun k : ℝ ↦ -((k : ℂ) ^ 2) * seriesH p k x y' z' r₀) =
        fun k : ℝ ↦ (Complex.I * (k : ℂ)) * (auxR k x y' z' - auxS p k x y' z' r₀) := by
      ext k
      by_cases hk0 : k = 0
      · subst hk0
        simp [seriesH]
      · simp only [seriesH]
        have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp
        rw [Complex.I_sq]
        ring
    rw [heq]
    have hS : Tendsto (fun k : ℝ ↦ auxS p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
        (nhds ((1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ))) := by
      have hsum : Tendsto
          (fun k : ℝ ↦
            ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ))
          (nhdsWithin 0 {0}ᶜ)
          (nhds (∑ l ∈ Finset.range p, (if l = 0 then (1 : ℂ) else 0) *
            (integralK (l : ℤ) x y' z' : ℂ))) :=
        tendsto_finset_sum_c _ _ _ (fun l _ ↦ (tendsto_seriesCoeffA_zero p l hp r₀).mul_const _)
      rw [sum_range_ite_zero_eq hp (fun l ↦ (integralK (l : ℤ) x y' z' : ℂ))] at hsum
      simp only [Nat.cast_zero] at hsum
      have hS_raw := ((tendsto_cexp_I_mul_zero r₀).const_mul (1 / (4 * (Real.pi : ℂ)))).mul hsum
      rw [mul_one] at hS_raw
      exact hS_raw
    have hik : Tendsto (fun k : ℝ ↦ Complex.I * (k : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun k : ℝ ↦ Complex.I * (k : ℂ)) := by fun_prop
      simpa using tendsto_nhdsWithin_zero_of_continuous hcont
    simpa using hik.mul ((tendsto_auxR_zero x y' z').sub hS)
  have htot := hk2H.add ((tendsto_auxQ_zero hp x y' z' r₀).const_mul (z' : ℂ))
  have heq :
      0 + (z' : ℂ) * ((1 / (4 * (Real.pi : ℂ))) *
          (-(integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))) =
      (laplaceDy'2H x y' z' : ℂ) := by
    simp only [laplaceDy'2H]
    push_cast
    ring
  rwa [heq] at htot

/-- Laplace limit of $H(x, y', z')$ as $k \to 0$ for $p \ge 2$ (corrected Eq. `(H9)`):
$\lim_{k \to 0} H(x, y', z') = \frac{y' k_0 - k_1}{4\pi}$. -/
theorem tendsto_seriesH_zero {p : ℕ} (hp : 2 ≤ p) (x y' z' r₀ : ℝ) :
    Tendsto (fun k : ℝ ↦ seriesH p k x y' z' r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceH x y' z' : ℂ)) := by
  let num : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) * (integralK 0 x y' z' : ℂ) -
      Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ)
  have hcoeff_deriv : ∀ l : ℕ,
      HasDerivAt (fun k : ℝ ↦ seriesCoeffA p l k r₀)
        (if l = 0 then (if 2 ≤ p then -Complex.I * (r₀ : ℂ) else 0)
         else if l = 1 then Complex.I
         else 0) 0 := by
    intro l
    rcases l with _ | _ | l''
    · have hp0 : p - 0 = p := Nat.sub_zero p
      have hd_sum : HasDerivAt
          (fun k : ℝ ↦ expTruncAux p (-Complex.I * (k : ℂ) * (r₀ : ℂ)))
          (∑ m ∈ Finset.range p,
            if m = 1 then -Complex.I * (r₀ : ℂ) else 0) 0 := by
        unfold expTruncAux
        refine HasDerivAt.fun_sum (fun m _ ↦ ?_)
        rcases m with _ | _ | m''
        · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
        · have hid : HasDerivAt (fun k : ℝ ↦ (k : ℂ)) 1 (0 : ℝ) := by
            simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          have hmul := (hid.const_mul (-Complex.I)).mul_const (r₀ : ℂ)
          simpa using hmul
        · have hid : HasDerivAt (fun k : ℝ ↦ (k : ℂ)) 1 (0 : ℝ) := by
            simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          have hpow := ((hid.const_mul (-Complex.I)).mul_const (r₀ : ℂ)).pow (m'' + 2)
          have hdiv := hpow.div_const (((m'' + 2).factorial : ℂ))
          simpa using hdiv
      have hsum_val :
          (∑ m ∈ Finset.range p, if m = 1 then -Complex.I * (r₀ : ℂ) else 0) =
            -Complex.I * (r₀ : ℂ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro m _ hm1
          simp [hm1]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hsum_val] at hd_sum
      have hfun : (fun k : ℝ ↦ seriesCoeffA p 0 k r₀) =
          fun k : ℝ ↦ expTruncAux p (-Complex.I * (k : ℂ) * (r₀ : ℂ)) := by
        ext k
        simp [seriesCoeffA, hp0]
      rw [hfun]
      simpa [hp] using hd_sum
    · have hid : HasDerivAt (fun k : ℝ ↦ (k : ℂ)) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have h1 : HasDerivAt (fun k : ℝ ↦ ((Complex.I * (k : ℂ)) ^ 1 / ((1 : ℕ).factorial : ℂ)))
          Complex.I 0 := by
        simpa using (hid.const_mul Complex.I)
      have h2_deriv : HasDerivAt
          (fun k : ℝ ↦ expTruncAux (p - 1) (-Complex.I * (k : ℂ) * (r₀ : ℂ)))
          (∑ m ∈ Finset.range (p - 1),
            ((m : ℂ) * (-Complex.I * (0 : ℂ) * (r₀ : ℂ)) ^ (m - 1) *
              (-Complex.I * (r₀ : ℂ))) / (m.factorial : ℂ)) 0 := by
        unfold expTruncAux
        refine HasDerivAt.fun_sum (fun m _ ↦ ?_)
        have hb := (hid.const_mul (-Complex.I)).mul_const (r₀ : ℂ)
        simpa using (hb.pow m).div_const (m.factorial : ℂ)
      have hprod := h1.fun_mul h2_deriv
      have hval0 : expTruncAux (p - 1) (-Complex.I * ((0 : ℝ) : ℂ) * (r₀ : ℂ)) = 1 := by
        rcases p with _ | _ | p''
        · omega
        · omega
        · simp [expTruncAux, Finset.sum_range_succ']
      rw [hval0] at hprod
      have hfun : (fun k : ℝ ↦ seriesCoeffA p 1 k r₀) =
          fun k : ℝ ↦ ((Complex.I * (k : ℂ)) ^ 1 / ((1 : ℕ).factorial : ℂ)) *
            expTruncAux (p - 1) (-Complex.I * (k : ℂ) * (r₀ : ℂ)) := rfl
      rw [hfun]
      simpa using hprod
    · have hid : HasDerivAt (fun k : ℝ ↦ (k : ℂ)) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have h1 : HasDerivAt
          (fun k : ℝ ↦ ((Complex.I * (k : ℂ)) ^ (l'' + 2) / (((l'' + 2).factorial : ℂ))))
          0 0 := by
        simpa using ((hid.const_mul Complex.I).pow (l'' + 2)).div_const (((l'' + 2).factorial : ℂ))
      have h2_deriv : HasDerivAt
          (fun k : ℝ ↦ expTruncAux (p - (l'' + 2)) (-Complex.I * (k : ℂ) * (r₀ : ℂ)))
          (∑ m ∈ Finset.range (p - (l'' + 2)),
            ((m : ℂ) * (-Complex.I * (0 : ℂ) * (r₀ : ℂ)) ^ (m - 1) *
              (-Complex.I * (r₀ : ℂ))) / (m.factorial : ℂ)) 0 := by
        unfold expTruncAux
        refine HasDerivAt.fun_sum (fun m _ ↦ ?_)
        have hb := (hid.const_mul (-Complex.I)).mul_const (r₀ : ℂ)
        simpa using (hb.pow m).div_const (m.factorial : ℂ)
      have hfun : (fun k : ℝ ↦ seriesCoeffA p (l'' + 2) k r₀) =
          fun k : ℝ ↦ ((Complex.I * (k : ℂ)) ^ (l'' + 2) / (((l'' + 2).factorial : ℂ))) *
            expTruncAux (p - (l'' + 2)) (-Complex.I * (k : ℂ) * (r₀ : ℂ)) := rfl
      rw [hfun]
      simpa using h1.fun_mul h2_deriv
  have hsum_deriv : HasDerivAt
      (fun k : ℝ ↦ ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x y' z' : ℂ))
      (-Complex.I * (r₀ : ℂ) * (integralK 0 x y' z' : ℂ) +
        Complex.I * (integralK 1 x y' z' : ℂ)) 0 := by
    have hd := HasDerivAt.fun_sum (fun l (_ : l ∈ Finset.range p) ↦
      (hcoeff_deriv l).mul_const (integralK (l : ℤ) x y' z' : ℂ))
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hval :
        (∑ l ∈ Finset.range (q + 2),
          (if l = 0 then (if 2 ≤ q + 2 then -Complex.I * (r₀ : ℂ) else 0)
           else if l = 1 then Complex.I
           else 0) * (integralK (l : ℤ) x y' z' : ℂ)) =
          -Complex.I * (r₀ : ℂ) * (integralK 0 x y' z' : ℂ) +
            Complex.I * (integralK 1 x y' z' : ℂ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest :
          (∑ x_1 ∈ Finset.range q,
            (if x_1 + 1 + 1 = 0 then (if 2 ≤ q + 2 then -Complex.I * (r₀ : ℂ) else 0)
             else if x_1 + 1 + 1 = 1 then Complex.I
             else 0) * (integralK ((x_1 + 1 + 1 : ℕ) : ℤ) x y' z' : ℂ)) = 0 := by
        refine Finset.sum_eq_zero (fun m _ ↦ ?_)
        simp
      rw [hrest]
      simp [hp]
      ring
    rwa [hval] at hd
  have hsum0 :
      (∑ l ∈ Finset.range p, seriesCoeffA p l 0 r₀ * (integralK (l : ℤ) x y' z' : ℂ)) =
        (integralK 0 x y' z' : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · have hp0 : p - 0 = p := Nat.sub_zero p
      have ha0 : seriesCoeffA p 0 0 r₀ = 1 := by
        simp only [seriesCoeffA, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          hp0, Complex.ofReal_zero, mul_zero, zero_mul]
        rcases p with _ | p'
        · omega
        · simp [expTruncAux, Finset.sum_range_succ']
      simp [ha0]
    · intro l _ hl0
      rcases l with _ | l'
      · exact absurd rfl hl0
      · simp [seriesCoeffA]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hid : HasDerivAt (fun k : ℝ ↦ (k : ℂ)) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hexp_y : HasDerivAt (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)))
      (Complex.I * (y' : ℂ)) 0 := by
    simpa using ((hid.const_mul Complex.I).mul_const (y' : ℂ)).cexp
  have hexp_r0 : HasDerivAt (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)))
      (Complex.I * (r₀ : ℂ)) 0 := by
    simpa using ((hid.const_mul Complex.I).mul_const (r₀ : ℂ)).cexp
  have hnum_deriv : HasDerivAt num
      (Complex.I * ((y' : ℂ) * (integralK 0 x y' z' : ℂ) - (integralK 1 x y' z' : ℂ))) 0 := by
    have h1 := hexp_y.mul_const (integralK 0 x y' z' : ℂ)
    have h2 := hexp_r0.fun_mul hsum_deriv
    rw [hsum0] at h2
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    ring
  have hnum0 : num 0 = 0 := by
    simp [num, hsum0]
  have hslope := hnum_deriv.tendsto_slope_zero
  have hmul := hslope.const_mul (1 / (4 * (Real.pi : ℂ) * Complex.I))
  have heq :
      (fun k : ℝ ↦ (1 / (4 * (Real.pi : ℂ) * Complex.I)) * (k⁻¹ • (num (0 + k) - num 0))) =
      fun k : ℝ ↦ num k / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
    ext k
    rw [zero_add, hnum0, sub_zero, Complex.real_smul]
    push_cast
    ring
  rw [heq] at hmul
  have hlim :
      (1 / (4 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ((y' : ℂ) * (integralK 0 x y' z' : ℂ) - (integralK 1 x y' z' : ℂ))) =
      (laplaceH x y' z' : ℂ) := by
    simp only [laplaceH]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
  rw [hlim] at hmul
  have hseries_eq :
      (fun k : ℝ ↦ seriesH p k x y' z' r₀) =
      fun k : ℝ ↦ num k / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
    ext k
    simp only [seriesH, auxR, auxS, num]
    ring
  rwa [hseries_eq]

/-- Counterexample for Eq. `(21)` (`BEM_Helmholtz_integrals.tex:310`): at $(x, y', z') = (1, 1, 1)$,
the printed formula $\frac{y' k_0 + k_1}{4\pi}$ is strictly greater than the true Laplace limit
$\frac{y' k_0 - k_1}{4\pi}$. -/
theorem erratum_H9_plus_sign_false :
    (1 * integralK 0 1 1 1 + integralK 1 1 1 1) / (4 * Real.pi) ≠ laplaceH 1 1 1 := by
  rw [laplaceH, ne_eq, div_eq_div_iff (by positivity) (by positivity)]
  have hk1 : integralK 1 1 1 1 =
      1 * (SignType.sign (1 : ℝ) : ℝ) * Real.arctan ((1 * 1) / (|1| * r3D 1 1 1)) +
        1 * Real.log |r3D 1 1 1 + 1| :=
    integralK_one 1 1 (by norm_num)
  have hr : r3D 1 1 1 = Real.sqrt 3 := by
    rw [r3D_def]
    norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have harc_pos : 0 < Real.arctan ((1 * 1) / (|1| * r3D 1 1 1)) := by
    rw [Real.arctan_pos, hr]
    positivity
  have hlog_pos : 0 < Real.log |r3D 1 1 1 + 1| := by
    rw [hr, abs_of_pos (by linarith), Real.log_pos_iff (by linarith)]
    linarith
  have hk1_pos : 0 < integralK 1 1 1 1 := by
    rw [hk1]
    simp only [sign_pos (zero_lt_one : (0 : ℝ) < 1), SignType.coe_one, one_mul]
    linarith
  nlinarith [Real.pi_pos]

/-- Direct limit refutation of the printed $+k_1$ sign in Eq. `(21)`
(`BEM_Helmholtz_integrals.tex:310`): for $p \ge 2$ and $(x, y', z') = (1, 1, 1)$,
`seriesH p k 1 1 1 r₀` does not converge to $(y' k_0 + k_1)/(4\pi)$ as $k \to 0$. -/
theorem not_tendsto_seriesH_plus_sign {p : ℕ} (hp : 2 ≤ p) (r₀ : ℝ) :
    ¬ Tendsto (fun k : ℝ ↦ seriesH p k 1 1 1 r₀) (nhdsWithin 0 {0}ᶜ)
      (nhds (((1 * integralK 0 1 1 1 + integralK 1 1 1 1) / (4 * Real.pi) : ℝ) : ℂ)) := by
  intro h
  have heq := tendsto_nhds_unique h (tendsto_seriesH_zero hp 1 1 1 r₀)
  exact erratum_H9_plus_sign_false (Complex.ofReal_injective heq)

end Papers.arxiv_2103_17196
