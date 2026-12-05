module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalBinomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Root-of-Unity Sets $K_\alpha$ and Hara--Hino Remainder Kernels

Foundational definitions and basic API for Section 3 of Stefan Gerhold and Thomas Simon, *A
converse to the neo-classical inequality with an application to the Mittag-Leffler function*
(`arXiv:2111.02747`), building on the canonical Gamma-binomial coefficient `Real.gammaChoose`:

1. **Root-of-unity sets $K_\alpha$**: the finite complex set
   $K_\alpha = \{ \exp(2 m \pi i / \alpha) : m \in \mathbb{Z},\; -\alpha/2 < m \le \alpha/2 \}$,
   its equivalence with $\{\omega \in \mathbb{C} \setminus \{0\} : \omega^\alpha = 1\}$, its
   cardinality $\lfloor \alpha/2 \rfloor - \lfloor -\alpha/2 \rfloor$, and its explicit forms for
   $0 < \alpha < 1$, odd $\lfloor \alpha \rfloor$, and even $\lfloor \alpha \rfloor$.
2. **Hara--Hino remainder kernel $F(t, \lambda, k)$**: real denominator expansion, positivity,
   monotonicity in $k$, and integrability on $(0, 1)$.

## Main declarations

* `rootsOfUnitySet`, `rootsOfUnitySet_def`, `card_rootsOfUnitySet`, `one_mem_rootsOfUnitySet`,
  `mem_rootsOfUnitySet_iff_exp`, `mem_rootsOfUnitySet_iff_cpow`, `rootsOfUnitySet_of_lt_one`,
  `card_rootsOfUnitySet_of_odd_floor`, `rootsOfUnitySet_eq_image_Icc`,
  `card_rootsOfUnitySet_of_even_floor`: the complex root-of-unity set $K_\alpha$.
* `haraHinoKernel`, `haraHinoKernel_def`, `haraHinoKernel_eq_real`, `haraHinoKernel_pos`,
  `haraHinoKernel_le_zero`, `integrableOn_haraHinoKernel`, `intervalIntegrable_haraHinoKernel`:
  the Hara--Hino integral remainder kernel $F(t, \lambda, k)$.

## Source correspondence

In `mittag-leffler06.tex` (`\label{se:prelim}`):
* Fractional binomial coefficient $\binom{\alpha k}{\alpha j}$ (`\eqref{eq:nc}`,
  `\eqref{eq:cnc1 xy}`, `\eqref{eq:cnc2 xy}`, `\eqref{eq:binom}`): re-exported from
  `PaperLib.Analysis.SpecialFunctions.GammaBinomial` (`Real.gammaChoose`).
* `\eqref{eq:K exp}`: `rootsOfUnitySet`, `mem_rootsOfUnitySet_iff_exp`,
  `mem_rootsOfUnitySet_iff_cpow`.
* `\eqref{eq:def F}`: `haraHinoKernel`, `haraHinoKernel_eq_real`, `haraHinoKernel_pos`,
  `haraHinoKernel_le_zero`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Complex Root-of-Unity Set $K_\alpha$ -/

/-- The finite set $K_\alpha = \{ \exp(2 m \pi i / \alpha) : m \in \mathbb{Z},\;
-\alpha / 2 < m \le \alpha / 2 \}$ of complex roots of $\omega^\alpha = 1$. -/
@[expose] noncomputable def rootsOfUnitySet (α : ℝ) : Finset ℂ :=
  (Finset.Ioc ⌊-α / 2⌋ ⌊α / 2⌋).image
    (fun m : ℤ ↦ Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (α : ℂ)))

/-- Definitional unfolding of `rootsOfUnitySet`. -/
lemma rootsOfUnitySet_def (α : ℝ) :
    rootsOfUnitySet α = (Finset.Ioc ⌊-α / 2⌋ ⌊α / 2⌋).image
      (fun m : ℤ ↦ Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (α : ℂ))) := rfl

private lemma injOn_exp_two_pi_div {α : ℝ} (hα : 0 < α) :
    Set.InjOn (fun m : ℤ ↦ Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (α : ℂ)))
      (Finset.Ioc ⌊-α / 2⌋ ⌊α / 2⌋) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hm₁ hm₂
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him := congrArg Complex.im hk
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1 : (2 * (m₁ : ℂ) * Real.pi * Complex.I / (α : ℂ)).im =
      2 * (m₁ : ℝ) * Real.pi / α := by
    rw [show 2 * (m₁ : ℂ) * Real.pi * Complex.I / (α : ℂ) =
      ((2 * (m₁ : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have h2 : (2 * (m₂ : ℂ) * Real.pi * Complex.I / (α : ℂ)).im =
      2 * (m₂ : ℝ) * Real.pi / α := by
    rw [show 2 * (m₂ : ℂ) * Real.pi * Complex.I / (α : ℂ) =
      ((2 * (m₂ : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [Complex.add_im, h1, h2] at him
  have hk_im : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (k : ℝ) := by
    rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [hk_im] at him
  have hdiff : |(m₁ : ℝ) - (m₂ : ℝ)| < α := by
    rw [abs_lt]; constructor <;> linarith
  have hk0 : k = 0 := by
    have habs : |(k : ℝ)| * α = |(m₁ : ℝ) - (m₂ : ℝ)| := by
      have hmul : (k : ℝ) * α = (m₁ : ℝ) - (m₂ : ℝ) := by
        have hα0 : α ≠ 0 := hα.ne'
        field_simp [hα0] at him
        linarith [Real.pi_ne_zero]
      rw [← abs_of_pos hα, ← abs_mul, hmul]
    have hki : |k| < 1 := by
      exact_mod_cast (by nlinarith : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hki; omega
    · rw [abs_of_neg h0] at hki; omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  have hcast : (m₁ : ℂ) = (m₂ : ℂ) := by
    have hnum : 2 * (m₁ : ℂ) * Real.pi * Complex.I = 2 * (m₂ : ℂ) * Real.pi * Complex.I :=
      (div_left_inj₀ hαc).mp hk
    have hfac : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact mul_left_cancel₀ hfac (by linear_combination hnum)
  exact Int.cast_injective hcast

/-- Cardinality of $K_\alpha$ for $\alpha > 0$: $|K_\alpha| = \lfloor \alpha/2 \rfloor -
\lfloor -\alpha/2 \rfloor$. -/
theorem card_rootsOfUnitySet {α : ℝ} (hα : 0 < α) :
    (rootsOfUnitySet α).card = (⌊α / 2⌋ - ⌊-α / 2⌋).toNat := by
  rw [rootsOfUnitySet_def, Finset.card_image_of_injOn (injOn_exp_two_pi_div hα), Int.card_Ioc]

/-- Always $1 \in K_\alpha$ for $\alpha > 0$. -/
theorem one_mem_rootsOfUnitySet {α : ℝ} (hα : 0 < α) : (1 : ℂ) ∈ rootsOfUnitySet α := by
  rw [rootsOfUnitySet_def, Finset.mem_image]
  refine ⟨0, Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by push_cast; linarith),
    Int.le_floor.mpr (by push_cast; linarith)⟩, by simp⟩

/-- Equivalence $K_\alpha = \{ \mathrm{e}^{i\theta} : -\pi < \theta \le \pi,\;
\mathrm{e}^{i\theta\alpha} = 1 \}$ for $\alpha > 0$. -/
theorem mem_rootsOfUnitySet_iff_exp {α : ℝ} (hα : 0 < α) {ω : ℂ} :
    ω ∈ rootsOfUnitySet α ↔
      ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧
        ω = Complex.exp ((θ : ℂ) * Complex.I) ∧
        Complex.exp ((θ : ℂ) * (α : ℂ) * Complex.I) = 1 := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  constructor
  · intro hω
    rw [rootsOfUnitySet_def, Finset.mem_image] at hω
    obtain ⟨m, hm, rfl⟩ := hω
    rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hm
    refine ⟨2 * (m : ℝ) * Real.pi / α, ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hα]; nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hα]; nlinarith [Real.pi_pos]
    · congr 1; push_cast; ring
    · have heq : ((2 * (m : ℝ) * Real.pi / α : ℝ) : ℂ) * (α : ℂ) * Complex.I =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hαc]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  · rintro ⟨θ, hθ_lo, hθ_hi, rfl, hpow⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hpow.trans Complex.exp_zero.symm)
    have him := congrArg Complex.im hm
    have h1 : ((θ : ℂ) * (α : ℂ) * Complex.I).im = θ * α := by
      rw [show (θ : ℂ) * (α : ℂ) * Complex.I = ((θ * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have hk_im : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (m : ℝ) := by
      rw [show (m : ℂ) * (2 * Real.pi * Complex.I) =
        ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have him' : θ * α = 2 * Real.pi * (m : ℝ) := by simpa [h1, hk_im] using him
    have hθ_eq : θ = 2 * (m : ℝ) * Real.pi / α := by
      rw [eq_div_iff hα.ne']
      linarith [Real.pi_ne_zero]
    rw [rootsOfUnitySet_def, Finset.mem_image]
    refine ⟨m, Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr ?_, Int.le_floor.mpr ?_⟩, ?_⟩
    · have : -Real.pi * α < θ * α := mul_lt_mul_of_pos_right hθ_lo hα
      rw [hθ_eq, div_mul_cancel₀ _ hα.ne'] at this
      nlinarith [Real.pi_pos]
    · have : θ * α ≤ Real.pi * α := mul_le_mul_of_nonneg_right hθ_hi hα.le
      rw [hθ_eq, div_mul_cancel₀ _ hα.ne'] at this
      nlinarith [Real.pi_pos]
    · congr 1; rw [hθ_eq]; push_cast; ring

/-- Equivalence $K_\alpha = \{ \omega \in \mathbb{C} \setminus \{0\} : \omega^\alpha = 1 \}$
(with respect to the principal complex power) for $\alpha > 0$. -/
theorem mem_rootsOfUnitySet_iff_cpow {α : ℝ} (hα : 0 < α) {ω : ℂ} :
    ω ∈ rootsOfUnitySet α ↔ ω ≠ 0 ∧ ω ^ (α : ℂ) = 1 := by
  rw [mem_rootsOfUnitySet_iff_exp hα]
  constructor
  · rintro ⟨θ, hθ_lo, hθ_hi, rfl, hpow⟩
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [hθ_lo]) (by simp [hθ_hi]),
      show (θ : ℂ) * Complex.I * (α : ℂ) = (θ : ℂ) * (α : ℂ) * Complex.I by ring, hpow]
  · rintro ⟨hω0, hcpow⟩
    rw [Complex.cpow_def_of_ne_zero hω0] at hcpow
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hcpow.trans Complex.exp_zero.symm)
    have hre := congrArg Complex.re hk
    have hk_re : ((k : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by
      rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    have hre' : (Complex.log ω).re * α = 0 := by simpa [hk_re] using hre
    have hlog_re : (Complex.log ω).re = 0 := (mul_eq_zero.mp hre').resolve_right hα.ne'
    refine ⟨(Complex.log ω).im, Complex.neg_pi_lt_log_im ω, Complex.log_im_le_pi ω, ?_, ?_⟩
    · nth_rw 1 [← Complex.exp_log hω0]
      congr 1
      apply Complex.ext <;> simp [hlog_re]
    · have hlog_eq : Complex.log ω = ((Complex.log ω).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hlog_re]
      rw [show (((Complex.log ω).im : ℝ) : ℂ) * (α : ℂ) * Complex.I =
        (((Complex.log ω).im : ℝ) : ℂ) * Complex.I * (α : ℂ) by ring, ← hlog_eq, hcpow]

/-- For $0 < \alpha < 1$, $K_\alpha = \{1\}$. -/
theorem rootsOfUnitySet_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    rootsOfUnitySet α = {1} := by
  have h1 : ⌊-α / 2⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have h2 : ⌊α / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [rootsOfUnitySet_def, h1, h2]
  have hioc : Finset.Ioc (-1 : ℤ) 0 = {0} := by decide
  rw [hioc, Finset.image_singleton]
  simp

/-- For $\alpha > 0$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ odd,
$|K_\alpha| = \lfloor \alpha \rfloor_+$. -/
theorem card_rootsOfUnitySet_of_odd_floor {α : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (hodd : Odd ⌊α⌋₊) :
    (rootsOfUnitySet α).card = ⌊α⌋₊ := by
  obtain ⟨m, hm⟩ := hodd
  have hlo : (2 * m + 1 : ℝ) < α := by
    have hlt := lt_of_le_of_ne (Nat.floor_le hα.le) (hnotint ⌊α⌋₊).symm
    rw [hm] at hlt; push_cast at hlt ⊢; exact hlt
  have hhi : α < 2 * m + 2 := by
    have hlt := Nat.lt_floor_add_one α
    rw [hm] at hlt; push_cast at hlt ⊢; linarith
  have hf1 : ⌊α / 2⌋ = (m : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hf2 : ⌊-α / 2⌋ = -(m : ℤ) - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [card_rootsOfUnitySet hα, hf1, hf2, hm]
  omega

/-- For $2m < \alpha < 2m + 1$ ($m \in \mathbb{N}$), $K_\alpha = \{ \exp(2 j \pi i / \alpha) :
-m \le j \le m \}$. -/
theorem rootsOfUnitySet_eq_image_Icc {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1) :
    rootsOfUnitySet α = (Finset.Icc (-(m : ℤ)) (m : ℤ)).image
      (fun j : ℤ ↦ Complex.exp (2 * (j : ℂ) * Real.pi * Complex.I / (α : ℂ))) := by
  have hf1 : ⌊α / 2⌋ = (m : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hf2 : ⌊-α / 2⌋ = -(m : ℤ) - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [rootsOfUnitySet_def, hf1, hf2]
  congr 1
  ext j
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- For $2m < \alpha < 2m + 1$ ($m \in \mathbb{N}$), $|K_\alpha| = 2m + 1$. -/
theorem card_rootsOfUnitySet_of_even_floor {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1) :
    (rootsOfUnitySet α).card = 2 * m + 1 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hα : 0 < α := by linarith
  have hf1 : ⌊α / 2⌋ = (m : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hf2 : ⌊-α / 2⌋ = -(m : ℤ) - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [card_rootsOfUnitySet hα, hf1, hf2]
  omega

/-! ### Hara--Hino Remainder Kernel $F(t, \lambda, k)$ -/

/-- The Hara--Hino remainder kernel $F(t, \lambda, k)$ on $(0, 1)$. -/
@[expose] noncomputable def haraHinoKernel (α t lam : ℝ) (k : ℕ) : ℝ :=
  t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
    (1 / ‖((t ^ α : ℝ) : ℂ) -
        ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 +
      lam ^ (α * (k : ℝ)) /
        ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2)

/-- Definitional unfolding of `haraHinoKernel`. -/
lemma haraHinoKernel_def (α t lam : ℝ) (k : ℕ) :
    haraHinoKernel α t lam k = t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
      (1 / ‖((t ^ α : ℝ) : ℂ) -
          ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 +
        lam ^ (α * (k : ℝ)) /
          ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2) := rfl

private lemma rpow_sq_eq_two_mul_of_nonneg {x : ℝ} (hx : 0 ≤ x) (α : ℝ) :
    (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_natCast (x ^ α), mul_comm 2 α, ← Real.rpow_mul hx]; push_cast; rfl

private lemma cexp_neg_mul_pi_mul_I (α : ℝ) :
    Complex.exp (-(α : ℂ) * Real.pi * Complex.I) =
      (Real.cos (α * Real.pi) : ℂ) - (Real.sin (α * Real.pi) : ℂ) * Complex.I := by
  rw [show -(α : ℂ) * Real.pi * Complex.I = ((-(α * Real.pi) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Real trigonometric expansion of the complex squared-norm denominators in `haraHinoKernel`
for $t \ge 0$ and $\lambda \ge 0$. -/
theorem haraHinoKernel_eq_real {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) (α : ℝ) (k : ℕ) :
    haraHinoKernel α t lam k = t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
      (1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) +
        lam ^ (α * (k : ℝ)) /
          ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1)) := by
  have hnorm1 : ‖((t ^ α : ℝ) : ℂ) -
      ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 =
      t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) := by
    rw [cexp_neg_mul_pi_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq (α * Real.pi)
    nlinarith [rpow_sq_eq_two_mul_of_nonneg ht α, rpow_sq_eq_two_mul_of_nonneg hlam α]
  have hnorm2 : ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
      (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2 =
      (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 := by
    rw [cexp_neg_mul_pi_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq (α * Real.pi)
    nlinarith [rpow_sq_eq_two_mul_of_nonneg (mul_nonneg hlam ht) α]
  rw [haraHinoKernel_def, hnorm1, hnorm2]

private lemma sin_mul_pi_ne_zero_of_not_nat {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n) :
    Real.sin (α * Real.pi) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0
    push_cast at hm
    apply hnotint m
    exact mul_right_cancel₀ Real.pi_ne_zero hm.symm
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith [Real.pi_pos]

private lemma shiftedQuadDenom_pos {α u v : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hu : 0 ≤ u) (hv : 0 < v) :
    0 < u ^ (2 * α) - 2 * u ^ α * v ^ α * Real.cos (α * Real.pi) + v ^ (2 * α) := by
  have hsin_ne := sin_mul_pi_ne_zero_of_not_nat hα hnotint
  have hid : u ^ (2 * α) - 2 * u ^ α * v ^ α * Real.cos (α * Real.pi) + v ^ (2 * α) =
      (u ^ α - v ^ α * Real.cos (α * Real.pi)) ^ 2 + (v ^ α * Real.sin (α * Real.pi)) ^ 2 := by
    rw [← rpow_sq_eq_two_mul_of_nonneg hu α, ← rpow_sq_eq_two_mul_of_nonneg hv.le α]
    linear_combination -(v ^ α) ^ 2 * Real.sin_sq_add_cos_sq (α * Real.pi)
  rw [hid]
  have hv_pos : 0 < v ^ α := Real.rpow_pos_of_pos hv α
  positivity

/-- Strict positivity $F(t, \lambda, k) > 0$ for $\alpha > 0$, $\alpha \notin \mathbb{N}$,
$t \in (0, 1)$, $\lambda > 0$, and $k \in \mathbb{N}$. -/
theorem haraHinoKernel_pos {α t lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (ht0 : 0 < t) (ht1 : t < 1) (hlam : 0 < lam) (k : ℕ) :
    0 < haraHinoKernel α t lam k := by
  rw [haraHinoKernel_eq_real ht0.le hlam.le]
  have hd1 := shiftedQuadDenom_pos hα hnotint ht0.le hlam
  have hd2 : 0 < (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 := by
    simpa [Real.one_rpow] using
      shiftedQuadDenom_pos hα hnotint (mul_pos hlam ht0).le zero_lt_one
  have h1 : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht0 (α - 1)
  have h2 : 0 < (1 - t) ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < lam ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos hlam _
  positivity

/-- Antitonicity in $k$: $F(t, \lambda, k) \le F(t, \lambda, 0)$ for $\alpha > 0$,
$\alpha \notin \mathbb{N}$, $t \in (0, 1)$, $\lambda \in (0, 1]$, and $k \in \mathbb{N}$. -/
theorem haraHinoKernel_le_zero {α t lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (ht0 : 0 < t) (ht1 : t < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    haraHinoKernel α t lam k ≤ haraHinoKernel α t lam 0 := by
  rw [haraHinoKernel_eq_real ht0.le hlam0.le, haraHinoKernel_eq_real ht0.le hlam0.le]
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
  have hd1 := shiftedQuadDenom_pos hα hnotint ht0.le hlam0
  have hd2 : 0 < (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 := by
    simpa [Real.one_rpow] using
      shiftedQuadDenom_pos hα hnotint (mul_pos hlam0 ht0).le zero_lt_one
  have hpow1 : (1 - t) ^ (α * (k : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hpow2 : lam ^ (α * (k : ℝ)) ≤ 1 :=
    Real.rpow_le_one hlam0.le hlam1 (by positivity)
  have hbrac_le : 1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) +
      lam ^ (α * (k : ℝ)) /
        ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) ≤
      1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) +
        1 / ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hpow2 hd2.le)
  have hbrac_nn : 0 ≤ 1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) +
      lam ^ (2 * α)) +
      lam ^ (α * (k : ℝ)) /
        ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) := by
    positivity
  have hfront_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht0.le _
  calc t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) * _
      ≤ t ^ (α - 1) * 1 * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hfront_nn) hbrac_nn
    _ ≤ t ^ (α - 1) * 1 * _ :=
        mul_le_mul_of_nonneg_left hbrac_le (by positivity)

/-- Integrability of $t \mapsto F(t, \lambda, k)$ on $(0, 1)$ for $\alpha > 0$,
$\alpha \notin \mathbb{N}$, $\lambda \in (0, 1]$, and $k \in \mathbb{N}$. -/
theorem integrableOn_haraHinoKernel {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ haraHinoKernel α t lam k) (Ioo 0 1) := by
  have hsin := sin_mul_pi_ne_zero_of_not_nat hα hnotint
  have hd1_lo : 0 < lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 := by positivity
  have hd2_lo : 0 < Real.sin (α * Real.pi) ^ 2 := by positivity
  set C : ℝ := (lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2)⁻¹ + (Real.sin (α * Real.pi) ^ 2)⁻¹
  have hbase : IntegrableOn (fun t : ℝ ↦ C * t ^ (α - 1)) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul C
  have hcont : ContinuousOn (fun t : ℝ ↦ haraHinoKernel α t lam k) (Ioo 0 1) := by
    refine ContinuousOn.congr ?_ fun t ht ↦ haraHinoKernel_eq_real ht.1.le hlam0.le α k
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo 0 1) :=
      ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.1.ne'
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (α * (k : ℝ))) (Ioo 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ ht ↦ Or.inl (by linarith [ht.2])
    have hc_tα : ContinuousOn (fun t : ℝ ↦ t ^ α) (Ioo 0 1) :=
      ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.1.ne'
    have hc_t2α : ContinuousOn (fun t : ℝ ↦ t ^ (2 * α)) (Ioo 0 1) :=
      ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.1.ne'
    have hc_ltα : ContinuousOn (fun t : ℝ ↦ (lam * t) ^ α) (Ioo 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id)
        fun _ ht ↦ Or.inl (mul_pos hlam0 ht.1).ne'
    have hc_lt2α : ContinuousOn (fun t : ℝ ↦ (lam * t) ^ (2 * α)) (Ioo 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id)
        fun _ ht ↦ Or.inl (mul_pos hlam0 ht.1).ne'
    have hd1_c : ContinuousOn (fun t : ℝ ↦
        t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) (Ioo 0 1) :=
      (hc_t2α.sub (((continuousOn_const.mul hc_tα).mul continuousOn_const).mul
        continuousOn_const)).add continuousOn_const
    have hd2_c : ContinuousOn (fun t : ℝ ↦
        (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) (Ioo 0 1) :=
      (hc_lt2α.sub ((continuousOn_const.mul hc_ltα).mul continuousOn_const)).add continuousOn_const
    exact (hc1.mul hc2).mul
      ((continuousOn_const.div hd1_c fun t ht ↦
          (shiftedQuadDenom_pos hα hnotint ht.1.le hlam0).ne').add
        (continuousOn_const.div hd2_c fun t ht ↦ by
          have := shiftedQuadDenom_pos hα hnotint (mul_pos hlam0 ht.1).le zero_lt_one
          simpa [Real.one_rpow] using this.ne'))
  refine hbase.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (haraHinoKernel_pos hα hnotint ht.1 ht.2 hlam0 k).le]
  refine (haraHinoKernel_le_zero hα hnotint ht.1 ht.2 hlam0 hlam1 k).trans ?_
  rw [haraHinoKernel_eq_real ht.1.le hlam0.le]
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
  have hid1 : t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) =
      (t ^ α - lam ^ α * Real.cos (α * Real.pi)) ^ 2 +
        lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 := by
    rw [← rpow_sq_eq_two_mul_of_nonneg ht.1.le α, ← rpow_sq_eq_two_mul_of_nonneg hlam0.le α]
    linear_combination -(lam ^ α) ^ 2 * Real.sin_sq_add_cos_sq (α * Real.pi)
  have hid2 : (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 =
      ((lam * t) ^ α - Real.cos (α * Real.pi)) ^ 2 + Real.sin (α * Real.pi) ^ 2 := by
    rw [← rpow_sq_eq_two_mul_of_nonneg (mul_pos hlam0 ht.1).le α]
    linear_combination -Real.sin_sq_add_cos_sq (α * Real.pi)
  have hge1 : lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 ≤
      t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) := by
    rw [hid1]; linarith [sq_nonneg (t ^ α - lam ^ α * Real.cos (α * Real.pi))]
  have hge2 : Real.sin (α * Real.pi) ^ 2 ≤
      (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 := by
    rw [hid2]; linarith [sq_nonneg ((lam * t) ^ α - Real.cos (α * Real.pi))]
  have hb1 : 1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) ≤
      (lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hd1_lo hge1
  have hb2 : 1 / ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1) ≤
      (Real.sin (α * Real.pi) ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hd2_lo hge2
  calc t ^ (α - 1) * (1 / _ + 1 / _)
      ≤ t ^ (α - 1) * C :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (Real.rpow_nonneg ht.1.le _)
    _ = C * t ^ (α - 1) := mul_comm _ _

/-- Interval integrability of $t \mapsto F(t, \lambda, k)$ on $[0, 1]$. -/
theorem intervalIntegrable_haraHinoKernel {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ haraHinoKernel α t lam k) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact integrableOn_haraHinoKernel hα hnotint hlam0 hlam1 k

end Papers.arxiv_2111_02747
