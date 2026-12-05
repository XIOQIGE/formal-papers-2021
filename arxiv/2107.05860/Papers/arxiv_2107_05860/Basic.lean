module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Trapezoidal Quadrature Errors, Conformal Substitutions, and Scalar Fractional Powers

This module formalizes the foundational scalar quadrature definitions and identities from Section 2
of Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to approximate
fractional powers of operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

Infinite and truncated trapezoidal sums on $\mathbb{R}$ are represented directly on the canonical
shared carriers `Quadrature.sincQuadInf` and `Quadrature.sincQuadTrunc` from
`PaperLib.NumericalAnalysis.Quadrature.SincQuadrature`.

## Main declarations

* `Papers.arxiv_2107_05860.quadError`: truncated trapezoidal quadrature error
  $\mathcal{E}_{M,N,h}(f) = \left|\int_{\mathbb{R}} f(x)\,\mathrm{d}x - T_{M,N,h}(f)\right|$.
* `Papers.arxiv_2107_05860.discretizationError`: infinite-grid discretization error
  $\mathcal{E}_D = \left|\int_{\mathbb{R}} f(x)\,\mathrm{d}x -
  h \sum_{\ell \in \mathbb{Z}} f(\ell h)\right|$.
* `Papers.arxiv_2107_05860.leftTruncError`, `rightTruncError`, `truncError`: left, right, and
  combined tail truncation errors $\mathcal{E}_{T_L}$, $\mathcal{E}_{T_R}$, and $\mathcal{E}_T$.
* `Papers.arxiv_2107_05860.quadError_le_discretizationError_add_trunc`: error decomposition
  $\mathcal{E}_{M,N,h}(f) \le \mathcal{E}_D + \mathcal{E}_{T_L} + \mathcal{E}_{T_R}$.
* `Papers.arxiv_2107_05860.transformedIntegrand`: change-of-variable integrand
  $g_\psi(x) = g(\psi(x))\psi'(x)$, together with change-of-variable identities on $(a, b)$ and
  $(0, +\infty)$.
* `Papers.arxiv_2107_05860.scalarResolventIntegrand`, `scalarFracQuad`, `scalarFracError`:
  the scalar resolvent integrand $g_\lambda(t) = t^{2\alpha - 1}(1 + t^2 \lambda)^{-1}$, scaled
  quadrature rule $\mathcal{Q}_{M,N,h}^\alpha$, and scalar fractional-power approximation error
  $E_{M,N,h}(\lambda)$, together with the exact integral identity for $\lambda^{-\alpha}$ and
  error identity
  $E_{M,N,h}(\lambda) = \frac{2\sin(\alpha\pi)}{\pi}\mathcal{E}_{M,N,h}(g_{\lambda,\psi})$.

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L216–231 (``): `quadError`, `discretizationError`,
  `leftTruncError`, `rightTruncError`, `truncError`, `quadError_le_discretizationError_add_trunc`.
* `Aceto_Novati_ArXiv2021.tex` L294–305, L325 (``, ``):
  `transformedIntegrand`, `integral_transformedIntegrand_Ioo`, `integral_transformedIntegrand_Ioi`.
* `Aceto_Novati_ArXiv2021.tex` L314–344 (``, ``, ``):
  `scalarResolventIntegrand`, `integral_scalarResolventIntegrand`, `scalarFracQuad`,
  `scalarFracError`, `scalarFracError_eq_mul_quadError`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_05860

open MeasureTheory Filter Set Quadrature
open scoped Topology

/-! ### Trapezoidal quadrature error decomposition -/

/-- Truncated trapezoidal quadrature error
$\mathcal{E}_{M,N,h}(f) = \left|\int_{\mathbb{R}} f(x)\,\mathrm{d}x -
h \sum_{\ell=-M}^{N} f(\ell h)\right|$. -/
noncomputable def quadError (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  |(∫ x : ℝ, f x) - sincQuadTrunc f h M N|

theorem quadError_def (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    quadError M N h f = |(∫ x : ℝ, f x) - sincQuadTrunc f h M N| := by rfl

/-- Discretization error of the infinite trapezoidal rule
$\mathcal{E}_D = \left|\int_{\mathbb{R}} f(x)\,\mathrm{d}x -
h \sum_{\ell \in \mathbb{Z}} f(\ell h)\right|$. -/
noncomputable def discretizationError (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  |(∫ x : ℝ, f x) - sincQuadInf f h|

theorem discretizationError_def (h : ℝ) (f : ℝ → ℝ) :
    discretizationError h f = |(∫ x : ℝ, f x) - sincQuadInf f h| := by rfl

/-- Left tail truncation error
$\mathcal{E}_{T_L} = h \sum_{\ell = -\infty}^{-M-1} |f(\ell h)| =
h \sum_{k=0}^{\infty} |f(-(M + 1 + k) h)|$. -/
noncomputable def leftTruncError (M : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  h * ∑' k : ℕ, |f ((-((M + 1 + k : ℕ) : ℤ) : ℝ) * h)|

theorem leftTruncError_def (M : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    leftTruncError M h f = h * ∑' k : ℕ, |f ((-((M + 1 + k : ℕ) : ℤ) : ℝ) * h)| := by rfl

/-- Right tail truncation error
$\mathcal{E}_{T_R} = h \sum_{\ell = N+1}^{+\infty} |f(\ell h)| =
h \sum_{k=0}^{\infty} |f((N + 1 + k) h)|$. -/
noncomputable def rightTruncError (N : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  h * ∑' k : ℕ, |f (((N + 1 + k : ℕ) : ℝ) * h)|

theorem rightTruncError_def (N : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    rightTruncError N h f = h * ∑' k : ℕ, |f (((N + 1 + k : ℕ) : ℝ) * h)| := by rfl

/-- Total truncation error $\mathcal{E}_T = \mathcal{E}_{T_L} + \mathcal{E}_{T_R}$. -/
noncomputable def truncError (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  leftTruncError M h f + rightTruncError N h f

theorem truncError_def (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    truncError M N h f = leftTruncError M h f + rightTruncError N h f := by rfl

@[simp] theorem quadError_nonneg (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    0 ≤ quadError M N h f := abs_nonneg _

@[simp] theorem discretizationError_nonneg (h : ℝ) (f : ℝ → ℝ) :
    0 ≤ discretizationError h f := abs_nonneg _

@[simp, grind =] theorem quadError_zero_func (M N : ℕ) (h : ℝ) :
    quadError M N h (fun _ ↦ 0) = 0 := by simp [quadError]

@[simp, grind =] theorem discretizationError_zero_func (h : ℝ) :
    discretizationError h (fun _ ↦ 0) = 0 := by simp [discretizationError]

@[simp, grind =] theorem leftTruncError_zero_func (M : ℕ) (h : ℝ) :
    leftTruncError M h (fun _ ↦ 0) = 0 := by simp [leftTruncError]

@[simp, grind =] theorem rightTruncError_zero_func (N : ℕ) (h : ℝ) :
    rightTruncError N h (fun _ ↦ 0) = 0 := by simp [rightTruncError]

@[simp, grind =] theorem truncError_zero_func (M N : ℕ) (h : ℝ) :
    truncError M N h (fun _ ↦ 0) = 0 := by simp [truncError]

theorem leftTruncError_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (f : ℝ → ℝ) :
    0 ≤ leftTruncError M h f :=
  mul_nonneg hh (tsum_nonneg fun _ ↦ abs_nonneg _)

theorem rightTruncError_nonneg {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (f : ℝ → ℝ) :
    0 ≤ rightTruncError N h f :=
  mul_nonneg hh (tsum_nonneg fun _ ↦ abs_nonneg _)

/-- Subtype-indexed representation $\mathcal{E}_{T_L} = h \sum_{\ell \le -M - 1} |f(\ell h)|$. -/
theorem leftTruncError_eq_tsum_subtype (M : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    leftTruncError M h f = h * ∑' ℓ : {ℓ : ℤ // ℓ ≤ -(M : ℤ) - 1}, |f ((ℓ : ℤ) * h)| := by
  rw [leftTruncError_def]
  congr 1
  let e : ℕ ≃ {ℓ : ℤ // ℓ ≤ -(M : ℤ) - 1} :=
    { toFun := fun k ↦ ⟨-((M + 1 + k : ℕ) : ℤ), by omega⟩
      invFun := fun ℓ ↦ (-(M : ℤ) - 1 - ℓ.1).toNat
      left_inv := fun k ↦ by dsimp only; omega
      right_inv := fun ℓ ↦ Subtype.ext (by dsimp only; have := ℓ.2; omega) }
  refine (tsum_congr fun k ↦ ?_).trans (Equiv.tsum_eq e (fun ℓ ↦ |f ((ℓ : ℤ) * h)|))
  dsimp [e]; push_cast; rfl

/-- Subtype-indexed representation $\mathcal{E}_{T_R} = h \sum_{\ell \ge N + 1} |f(\ell h)|$. -/
theorem rightTruncError_eq_tsum_subtype (N : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    rightTruncError N h f = h * ∑' ℓ : {ℓ : ℤ // (N : ℤ) + 1 ≤ ℓ}, |f ((ℓ : ℤ) * h)| := by
  rw [rightTruncError_def]
  congr 1
  let e : ℕ ≃ {ℓ : ℤ // (N : ℤ) + 1 ≤ ℓ} :=
    { toFun := fun k ↦ ⟨((N + 1 + k : ℕ) : ℤ), by omega⟩
      invFun := fun ℓ ↦ (ℓ.1 - (N : ℤ) - 1).toNat
      left_inv := fun k ↦ by dsimp only; omega
      right_inv := fun ℓ ↦ Subtype.ext (by dsimp only; have := ℓ.2; omega) }
  refine (tsum_congr fun k ↦ ?_).trans (Equiv.tsum_eq e (fun ℓ ↦ |f ((ℓ : ℤ) * h)|))
  dsimp [e]; push_cast; rfl

private lemma sum_Icc_int_eq_add_real (a : ℤ → ℝ) (M N : ℕ) :
    ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a l =
      (∑ j ∈ Finset.range M, a (-((j : ℤ) + 1))) + ∑ j ∈ Finset.range (N + 1), a (j : ℤ) := by
  let s_neg : Finset ℤ := (Finset.range M).image (fun j : ℕ ↦ -((j : ℤ) + 1))
  let s_pos : Finset ℤ := (Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ))
  have hdisj : Disjoint s_neg s_pos := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩; omega
  have hunion : Finset.Icc (-(M : ℤ)) (N : ℤ) = s_neg ∪ s_pos := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, s_neg, s_pos, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hx ↦ ?_, by rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega⟩
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact Or.inl ⟨(-x - 1).toNat, by omega, by omega⟩
    · exact Or.inr ⟨x.toNat, by omega, by omega⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ hij ↦ by omega),
    Finset.sum_image (fun _ _ _ _ hij ↦ Nat.cast_injective hij)]

private lemma tsum_int_sub_sum_Icc_eq_real {a : ℤ → ℝ} (ha : Summable a) (M N : ℕ) :
    (∑' l : ℤ, a l) - ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a l =
      (∑' k : ℕ, a (-((M + 1 + k : ℕ) : ℤ))) + ∑' k : ℕ, a ((N + 1 + k : ℕ) : ℤ) := by
  have ha_pos : Summable (fun j : ℕ ↦ a (j : ℤ)) := ha.comp_injective Nat.cast_injective
  have ha_neg : Summable (fun j : ℕ ↦ a (-((j : ℤ) + 1))) :=
    ha.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  have h1 : (∑' j : ℕ, a (((j + (N + 1) : ℕ) : ℤ))) = ∑' k : ℕ, a ((N + 1 + k : ℕ) : ℤ) :=
    tsum_congr fun k ↦ by congr 1; omega
  have h2 : (∑' j : ℕ, a (-(((j + M : ℕ) : ℤ) + 1))) = ∑' k : ℕ, a (-((M + 1 + k : ℕ) : ℤ)) :=
    tsum_congr fun k ↦ by congr 1; omega
  rw [tsum_of_nat_of_neg_add_one ha_pos ha_neg, sum_Icc_int_eq_add_real, ← h1, ← h2]
  linear_combination -(ha_pos.sum_add_tsum_nat_add (N + 1)) - ha_neg.sum_add_tsum_nat_add M

/-- Bound on the difference between the infinite and truncated trapezoidal sums in terms of
$\mathcal{E}_{T_L} + \mathcal{E}_{T_R}$ when the grid samples are summable. -/
theorem abs_sincQuadInf_sub_sincQuadTrunc_le_trunc (M N : ℕ) {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hsumm : Summable (fun ℓ : ℤ ↦ f (ℓ * h))) :
    |sincQuadInf f h - sincQuadTrunc f h M N| ≤
      leftTruncError M h f + rightTruncError N h f := by
  have hL : Summable (fun k : ℕ ↦ f (Int.cast (-((M + 1 + k : ℕ) : ℤ)) * h)) :=
    hsumm.comp_injective (i := fun k : ℕ ↦ -((M + 1 + k : ℕ) : ℤ))
      (fun _ _ hij ↦ by dsimp at hij; omega)
  have hR : Summable (fun k : ℕ ↦ f (Int.cast ((N + 1 + k : ℕ) : ℤ) * h)) :=
    hsumm.comp_injective (i := fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℤ))
      (fun _ _ hij ↦ by dsimp at hij; omega)
  rw [sincQuadInf_def, sincQuadTrunc_def, ← mul_sub,
    tsum_int_sub_sum_Icc_eq_real hsumm M N, abs_mul, abs_of_nonneg hh,
    leftTruncError_def, rightTruncError_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hh
  · calc |∑' k : ℕ, f (Int.cast (-((M + 1 + k : ℕ) : ℤ)) * h)|
        = ‖∑' k : ℕ, f (Int.cast (-((M + 1 + k : ℕ) : ℤ)) * h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (Int.cast (-((M + 1 + k : ℕ) : ℤ)) * h)‖ := norm_tsum_le_tsum_norm hL.norm
      _ = ∑' k : ℕ, |f ((-((M + 1 + k : ℕ) : ℤ) : ℝ) * h)| :=
          tsum_congr fun k ↦ by rw [Real.norm_eq_abs, Int.cast_neg]
  · calc |∑' k : ℕ, f ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h)|
        = ‖∑' k : ℕ, f ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f ((((N + 1 + k : ℕ) : ℤ) : ℝ) * h)‖ := norm_tsum_le_tsum_norm hR.norm
      _ = ∑' k : ℕ, |f (((N + 1 + k : ℕ) : ℝ) * h)| :=
          tsum_congr fun k ↦ by rw [Real.norm_eq_abs]; push_cast; rfl

/-- Trapezoidal quadrature error decomposition: for $h \ge 0$ and summable grid samples
$\ell \mapsto f(\ell h)$,
$\mathcal{E}_{M,N,h}(f) \le \mathcal{E}_D + \mathcal{E}_{T_L} + \mathcal{E}_{T_R}$. -/
theorem quadError_le_discretizationError_add_trunc (M N : ℕ) {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hsumm : Summable (fun ℓ : ℤ ↦ f (ℓ * h))) :
    quadError M N h f ≤
      discretizationError h f + leftTruncError M h f + rightTruncError N h f := by
  rw [quadError_def, discretizationError_def, add_assoc]
  calc
    |(∫ x : ℝ, f x) - sincQuadTrunc f h M N|
        = |((∫ x : ℝ, f x) - sincQuadInf f h) + (sincQuadInf f h - sincQuadTrunc f h M N)| := by
          ring_nf
    _ ≤ |(∫ x : ℝ, f x) - sincQuadInf f h| + |sincQuadInf f h - sincQuadTrunc f h M N| :=
          abs_add_le _ _
    _ ≤ |(∫ x : ℝ, f x) - sincQuadInf f h| +
          (leftTruncError M h f + rightTruncError N h f) :=
          add_le_add_right (abs_sincQuadInf_sub_sincQuadTrunc_le_trunc M N hh hsumm) _

/-- Variant of `quadError_le_discretizationError_add_trunc` phrased with `truncError`. -/
theorem quadError_le_discretizationError_add_truncError (M N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    {f : ℝ → ℝ} (hsumm : Summable (fun ℓ : ℤ ↦ f (ℓ * h))) :
    quadError M N h f ≤ discretizationError h f + truncError M N h f := by
  rw [truncError_def, ← add_assoc]
  exact quadError_le_discretizationError_add_trunc M N hh hsumm

/-! ### Conformal / monotone change of variables and scalar fractional power integral -/

/-- Change-of-variable integrand $g_\psi(x) = g(\psi(x)) \psi'(x)$ on $\mathbb{R}$. -/
noncomputable def transformedIntegrand (g ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (ψ x) * deriv ψ x

theorem transformedIntegrand_def (g ψ : ℝ → ℝ) :
    transformedIntegrand g ψ = fun x ↦ g (ψ x) * deriv ψ x := by rfl

@[simp, grind =] theorem transformedIntegrand_apply (g ψ : ℝ → ℝ) (x : ℝ) :
    transformedIntegrand g ψ x = g (ψ x) * deriv ψ x := by rfl

/-- Change-of-variables identity on a bounded open interval $(a, b)$: if
$\psi : \mathbb{R} \to \mathbb{R}$ is differentiable with $\psi'(x) > 0$ everywhere,
$\lim_{x \to -\infty} \psi(x) = a$, and $\lim_{x \to +\infty} \psi(x) = b$, then
$\int_{\mathbb{R}} g_\psi(x)\,\mathrm{d}x = \int_a^b g(t)\,\mathrm{d}t$. -/
theorem integral_transformedIntegrand_Ioo {g ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : ∀ x : ℝ, 0 < deriv ψ x)
    (ha : Tendsto ψ atBot (𝓝 a)) (hb : Tendsto ψ atTop (𝓝 b)) :
    ∫ x : ℝ, transformedIntegrand g ψ x = ∫ t in Ioo a b, g t := by
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hrange : ψ '' univ = Ioo a b := by
    ext y
    simp only [image_univ, mem_range, mem_Ioo]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · have hlt : ∀ᶠ z in atBot, ψ z ≤ ψ (x - 1) :=
          eventually_atBot.mpr ⟨x - 1, fun z hz ↦ hmono.le_iff_le.mpr hz⟩
        exact (le_of_tendsto ha hlt).trans_lt (hmono (by linarith))
      · have hgt : ∀ᶠ z in atTop, ψ (x + 1) ≤ ψ z :=
          eventually_atTop.mpr ⟨x + 1, fun z hz ↦ hmono.le_iff_le.mpr hz⟩
        exact (hmono (by linarith)).trans_le (ge_of_tendsto hb hgt)
    · rintro ⟨hya, hyb⟩
      obtain ⟨x₁, hx₁⟩ := (ha.eventually (gt_mem_nhds hya)).exists
      obtain ⟨x₂, hx₂⟩ := (hb.eventually (lt_mem_nhds hyb)).exists
      have hx₁₂ : x₁ ≤ x₂ := by
        by_contra hgt; push Not at hgt; linarith [hmono hgt]
      obtain ⟨c, -, hc⟩ := intermediate_value_Icc hx₁₂ hψ.continuous.continuousOn ⟨hx₁.le, hx₂.le⟩
      exact ⟨c, hc⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (hψ x).hasDerivAt.hasDerivWithinAt) hmono.injective.injOn g
  rw [hrange, Measure.restrict_univ] at hjac
  rw [hjac]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [transformedIntegrand_apply, abs_of_pos (hψ' x), smul_eq_mul, mul_comm]

/-- Change-of-variables identity on $(0, +\infty)$: if $\psi : \mathbb{R} \to \mathbb{R}$ is
differentiable with $\psi'(x) > 0$ everywhere, $\lim_{x \to -\infty} \psi(x) = 0$, and
$\lim_{x \to +\infty} \psi(x) = +\infty$, then
$\int_{\mathbb{R}} g_\psi(x)\,\mathrm{d}x = \int_0^{+\infty} g(t)\,\mathrm{d}t$. -/
theorem integral_transformedIntegrand_Ioi {g ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : ∀ x : ℝ, 0 < deriv ψ x)
    (h0 : Tendsto ψ atBot (𝓝 0)) (htop : Tendsto ψ atTop atTop) :
    ∫ x : ℝ, transformedIntegrand g ψ x = ∫ t in Ioi (0 : ℝ), g t := by
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hrange : ψ '' univ = Ioi (0 : ℝ) := by
    ext y
    simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨x, rfl⟩
      have hlt : ∀ᶠ z in atBot, ψ z ≤ ψ (x - 1) :=
        eventually_atBot.mpr ⟨x - 1, fun z hz ↦ hmono.le_iff_le.mpr hz⟩
      exact (le_of_tendsto h0 hlt).trans_lt (hmono (by linarith))
    · intro hy
      obtain ⟨x₁, hx₁⟩ := (h0.eventually (gt_mem_nhds hy)).exists
      obtain ⟨x₂, hx₂⟩ := (htop.eventually_ge_atTop y).exists
      have hx₁₂ : x₁ ≤ x₂ := by
        by_contra hgt; push Not at hgt; linarith [hmono hgt]
      obtain ⟨c, -, hc⟩ := intermediate_value_Icc hx₁₂ hψ.continuous.continuousOn ⟨hx₁.le, hx₂⟩
      exact ⟨c, hc⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (hψ x).hasDerivAt.hasDerivWithinAt) hmono.injective.injOn g
  rw [hrange, Measure.restrict_univ] at hjac
  rw [hjac]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [transformedIntegrand_apply, abs_of_pos (hψ' x), smul_eq_mul, mul_comm]

/-- Scalar resolvent integrand $g_\lambda(t) = t^{2\alpha - 1} (1 + t^2 \lambda)^{-1}$. -/
noncomputable def scalarResolventIntegrand (α lam t : ℝ) : ℝ :=
  t ^ (2 * α - 1) * (1 + t ^ 2 * lam)⁻¹

theorem scalarResolventIntegrand_def (α lam : ℝ) :
    scalarResolventIntegrand α lam = fun t ↦ t ^ (2 * α - 1) * (1 + t ^ 2 * lam)⁻¹ := by rfl

@[simp, grind =] theorem scalarResolventIntegrand_apply (α lam t : ℝ) :
    scalarResolventIntegrand α lam t = t ^ (2 * α - 1) * (1 + t ^ 2 * lam)⁻¹ := by rfl

/-- Exact scalar integral representation of $\lambda^{-\alpha}$: for $\alpha \in (0, 1)$ and
$\lambda > 0$,
$\frac{2 \sin(\alpha \pi)}{\pi} \int_0^{+\infty} t^{2\alpha - 1} (1 + t^2 \lambda)^{-1}\,\mathrm{d}t
= \lambda^{-\alpha}$. -/
theorem integral_scalarResolventIntegrand {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    (2 * Real.sin (α * Real.pi) / Real.pi) *
      (∫ t in Ioi (0 : ℝ), scalarResolventIntegrand α lam t) = lam ^ (-α) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (x / 2)
  have hψ_deriv_at : ∀ x : ℝ, HasDerivAt ψ ((1 / 2 : ℝ) * Real.exp (x / 2)) x := fun x ↦ by
    simpa [ψ, mul_comm] using ((hasDerivAt_id x).div_const (2 : ℝ)).exp
  have hψ_diff : Differentiable ℝ ψ := fun x ↦ (hψ_deriv_at x).differentiableAt
  have hψ_deriv : ∀ x : ℝ, deriv ψ x = (1 / 2 : ℝ) * Real.exp (x / 2) :=
    fun x ↦ (hψ_deriv_at x).deriv
  have hψ_pos : ∀ x : ℝ, 0 < deriv ψ x := fun x ↦ by rw [hψ_deriv]; positivity
  have hψ_bot : Tendsto ψ atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2))
  have hψ_top : Tendsto ψ atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  rw [← integral_transformedIntegrand_Ioi hψ_diff hψ_pos hψ_bot hψ_top]
  have hpt : ∀ x : ℝ, transformedIntegrand (scalarResolventIntegrand α lam) ψ x =
      (1 / 2 : ℝ) * (Real.exp ((1 - α) * (-x)) / (Real.exp (-x) + lam)) := by
    intro x
    rw [transformedIntegrand_apply, scalarResolventIntegrand_apply, hψ_deriv]
    dsimp [ψ]
    rw [← Real.exp_mul, ← Real.exp_nat_mul]
    have hx2 : (2 : ℕ) * (x / 2) = x := by push_cast; ring
    rw [hx2]
    have hnum : Real.exp (x / 2 * (2 * α - 1)) * (1 / 2 * Real.exp (x / 2)) =
        (1 / 2 : ℝ) * (Real.exp ((1 - α) * (-x)) * Real.exp x) := by
      calc Real.exp (x / 2 * (2 * α - 1)) * (1 / 2 * Real.exp (x / 2))
          = (1 / 2 : ℝ) * (Real.exp (x / 2 * (2 * α - 1)) * Real.exp (x / 2)) := by ring
        _ = (1 / 2 : ℝ) * Real.exp (x / 2 * (2 * α - 1) + x / 2) := by rw [← Real.exp_add]
        _ = (1 / 2 : ℝ) * Real.exp ((1 - α) * (-x) + x) := by congr 2; ring
        _ = (1 / 2 : ℝ) * (Real.exp ((1 - α) * (-x)) * Real.exp x) := by rw [Real.exp_add]
    have hden : 1 + Real.exp x * lam = (Real.exp (-x) + lam) * Real.exp x := by
      rw [add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    calc Real.exp (x / 2 * (2 * α - 1)) * (1 + Real.exp x * lam)⁻¹ * (1 / 2 * Real.exp (x / 2))
        = (Real.exp (x / 2 * (2 * α - 1)) * (1 / 2 * Real.exp (x / 2))) /
            (1 + Real.exp x * lam) := by ring
      _ = ((1 / 2 : ℝ) * (Real.exp ((1 - α) * (-x)) * Real.exp x)) /
            ((Real.exp (-x) + lam) * Real.exp x) := by rw [hnum, hden]
      _ = (1 / 2 : ℝ) * (Real.exp ((1 - α) * (-x)) / (Real.exp (-x) + lam)) := by
            rw [mul_div_assoc, mul_div_mul_right _ _ hexp_ne]
  simp_rw [hpt]
  have hneg_int : (∫ x : ℝ, Real.exp ((1 - α) * (-x)) / (Real.exp (-x) + lam)) =
      ∫ y : ℝ, Real.exp ((1 - α) * y) / (Real.exp y + lam) := by
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
      (fun y : ℝ ↦ Real.exp ((1 - α) * y) / (Real.exp y + lam))
    have himg : (fun x : ℝ ↦ -x) '' univ = univ :=
      Set.image_univ_of_surjective neg_surjective
    rw [himg, Measure.restrict_univ] at hjac
    simpa using hjac.symm
  rw [integral_const_mul, hneg_int]
  calc (2 * Real.sin (α * Real.pi) / Real.pi) *
        (1 / 2 * ∫ y : ℝ, Real.exp ((1 - α) * y) / (Real.exp y + lam))
      = (Real.sin (Real.pi * α) / Real.pi) *
          ∫ y : ℝ, Real.exp ((1 - α) * y) / (Real.exp y + lam) := by
        rw [mul_comm Real.pi α]; ring
    _ = lam ^ (-α) := integral_balakrishnanLogKernel hα0 hα1 hlam

/-- Scaled truncated trapezoidal quadrature rule
$\mathcal{Q}_{M,N,h}^\alpha(f) = \frac{2 \sin(\alpha \pi)}{\pi} h \sum_{\ell=-M}^{N} f(\ell h)$
for approximating $\lambda^{-\alpha}$. -/
noncomputable def scalarFracQuad (α : ℝ) (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * Real.sin (α * Real.pi) / Real.pi) * sincQuadTrunc f h M N

theorem scalarFracQuad_def (α : ℝ) (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    scalarFracQuad α M N h f =
      (2 * Real.sin (α * Real.pi) / Real.pi) * sincQuadTrunc f h M N := by rfl

@[simp, grind =] theorem scalarFracQuad_zero_func (α : ℝ) (M N : ℕ) (h : ℝ) :
    scalarFracQuad α M N h (fun _ ↦ 0) = 0 := by simp [scalarFracQuad]

@[simp, grind =] theorem scalarFracQuad_zero_step (α : ℝ) (M N : ℕ) (f : ℝ → ℝ) :
    scalarFracQuad α M N 0 f = 0 := by simp [scalarFracQuad]

/-- Scalar fractional-power quadrature error
$E_{M,N,h}(\lambda) = \left|\lambda^{-\alpha} - \mathcal{Q}_{M,N,h}^\alpha(f)\right|$. -/
noncomputable def scalarFracError (α : ℝ) (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  |lam ^ (-α) - scalarFracQuad α M N h f|

theorem scalarFracError_def (α : ℝ) (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    scalarFracError α M N h f lam = |lam ^ (-α) - scalarFracQuad α M N h f| := by rfl

@[simp] theorem scalarFracError_nonneg (α : ℝ) (M N : ℕ) (h : ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    0 ≤ scalarFracError α M N h f lam := abs_nonneg _

/-- If $\frac{2\sin(\alpha\pi)}{\pi} \int_{\mathbb{R}} f(x)\,\mathrm{d}x = \lambda^{-\alpha}$ for
$\alpha \in (0, 1)$, then
$E_{M,N,h}(\lambda) = \frac{2\sin(\alpha\pi)}{\pi} \mathcal{E}_{M,N,h}(f)$. -/
theorem scalarFracError_eq_mul_quadError {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (M N : ℕ) (h : ℝ) {f : ℝ → ℝ}
    (hint : (2 * Real.sin (α * Real.pi) / Real.pi) * (∫ x : ℝ, f x) = lam ^ (-α)) :
    scalarFracError α M N h f lam =
      (2 * Real.sin (α * Real.pi) / Real.pi) * quadError M N h f := by
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hfac : 0 ≤ 2 * Real.sin (α * Real.pi) / Real.pi := by positivity
  rw [scalarFracError_def, ← hint, scalarFracQuad_def, quadError_def, ← mul_sub, abs_mul,
    abs_of_nonneg hfac]

/-- Specialization of `scalarFracError_eq_mul_quadError` to a monotone diffeomorphism
$\psi : \mathbb{R} \to (0, +\infty)$:
$E_{M,N,h}(\lambda) = \frac{2\sin(\alpha\pi)}{\pi} \mathcal{E}_{M,N,h}(g_{\lambda,\psi})$. -/
theorem scalarFracError_transformedIntegrand {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (M N : ℕ) (h : ℝ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hψ' : ∀ x : ℝ, 0 < deriv ψ x)
    (h0 : Tendsto ψ atBot (𝓝 0)) (htop : Tendsto ψ atTop atTop) :
    scalarFracError α M N h (transformedIntegrand (scalarResolventIntegrand α lam) ψ) lam =
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        quadError M N h (transformedIntegrand (scalarResolventIntegrand α lam) ψ) := by
  refine scalarFracError_eq_mul_quadError hα0 hα1 M N h ?_
  rw [integral_transformedIntegrand_Ioi hψ hψ' h0 htop]
  exact integral_scalarResolventIntegrand hα0 hα1 hlam

end Papers.arxiv_2107_05860
