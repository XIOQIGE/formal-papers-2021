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

public import Papers.arxiv_2111_02747.EvenFloorBounds
public import Papers.arxiv_2111_02747.FractionalBinomialDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Converse Neo-Classical Hara--Hino Inequality for Even-Floor Exponents

Final part of Section 6 (`\label{se:even}`) of Stefan Gerhold and Thomas Simon, *A converse to the
neo-classical inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`),
establishing the strict inequality `\eqref{eq:goal2}` for non-integer exponents $\alpha > 2$ with
$\lfloor \alpha \rfloor$ even, $\lambda \in (0, 1]$, and $k \ge 1$:

1. **Root-of-unity modulus bound and large-$\lambda$ case (Lemma 6.1)**: bounds
   $\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k}$ by the symmetric
   cosine-modulus sum (`norm_sum_rootsOfUnitySet_le_evenFloor`) and deduces
   $\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k} \le
   \alpha (1 + \lambda)^{\alpha k}$ for $\lambda \in [1/2, 1]$
   (`sum_rootsOfUnitySet_le_of_half_le`).
2. **Monotonicity and small-$\lambda$ negativity on $(0, 1/2)$ (Lemmas 6.4--6.5)**: defines the
   comparison function `evenFloorLhs`, proves it is antitone on $(0, 1/2)$ via differentiation
   under the integral sign (`antitoneOn_evenFloorLhs`), proves it is strictly negative for
   $\lambda \to 0^+$ via Lemma 6.2 and Lemma 6.3 (`eventually_evenFloorLhs_lt_zero`), and combines
   both to obtain `evenFloorLhs α k lam < 0` on $(0, 1/2)$ (`evenFloorLhs_lt_zero`).
3. **Final Hara--Hino remainder bound**: proves the scaled lower bound on
   $\int_0^1 F(t, \lambda, k)\,dt$ (`integral_haraHinoKernel_ge_evenFloor`) and concludes
   `\eqref{eq:goal2}` across $(0, 1]$ (`evenFloor_haraHino_rhs_lt`).

## Main declarations

* `norm_sum_rootsOfUnitySet_le_evenFloor`: symmetric cosine-modulus upper bound on
  $\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k}$.
* `sum_rootsOfUnitySet_le_of_half_le`: Lemma 6.1 (`\label{le:big la}`) on $[1/2, 1]$.
* `evenFloorLhs`, `evenFloorLhs_def`: the left-hand side of `\eqref{eq:goal3}`.
* `strictAntiOn_evenFloorLhs`, `antitoneOn_evenFloorLhs`: strict decrease and antitonicity of
  `evenFloorLhs` on $(0, 1/2)$.
* `eventually_evenFloorLhs_lt_zero`: negativity of `evenFloorLhs` as $\lambda \to 0^+$.
* `evenFloorLhs_lt_zero`: strict negativity of `evenFloorLhs` on $(0, 1/2)$.
* `integral_haraHinoKernel_ge_evenFloor`: scaled lower bound on $\int_0^1 F(t, \lambda, k)\,dt$.
* `evenFloor_haraHino_rhs_lt`: strict upper bound on the Hara--Hino right-hand side across $(0, 1]$.

## Source correspondence

* `mittag-leffler06.tex`, Section 6 (`\label{se:even}`):
  - Lemma 6.1 (`\label{le:big la}`, `\eqref{eq:K abs}`): `norm_sum_rootsOfUnitySet_le_evenFloor`,
    `sum_rootsOfUnitySet_le_of_half_le`.
  - `\eqref{eq:F lower}`: `integral_haraHinoKernel_ge_evenFloor`.
  - `\eqref{eq:est sum}`, `\eqref{eq:goal3}`: `evenFloorLhs`, `evenFloorLhs_lt_zero`.
  - Lemma 6.4 (`\label{le:decrease}`): `strictAntiOn_evenFloorLhs`, `antitoneOn_evenFloorLhs`.
  - Lemma 6.5 (`\label{le:la small}`): `eventually_evenFloorLhs_lt_zero`.
  - `\eqref{eq:goal2}`: `evenFloor_haraHino_rhs_lt`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Floor identities and root-of-unity modulus bounds -/

private lemma natFloor_div_two_of_bounds {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1) :
    ⌊α⌋₊ / 2 = m := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfl : ⌊α⌋₊ = 2 * m :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  omega

private lemma injOn_exp_Icc {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (_hhi : α < 2 * (m : ℝ) + 1) :
    Set.InjOn (fun j : ℤ ↦ Complex.exp (2 * (j : ℂ) * Real.pi * Complex.I / (α : ℂ)))
      (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hα0 : 0 < α := by linarith
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  obtain ⟨r, hr⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him := congrArg Complex.im hr
  have h1 : (2 * (j₁ : ℂ) * Real.pi * Complex.I / (α : ℂ)).im =
      2 * (j₁ : ℝ) * Real.pi / α := by
    rw [show 2 * (j₁ : ℂ) * Real.pi * Complex.I / (α : ℂ) =
      ((2 * (j₁ : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have h2 : (2 * (j₂ : ℂ) * Real.pi * Complex.I / (α : ℂ)).im =
      2 * (j₂ : ℝ) * Real.pi / α := by
    rw [show 2 * (j₂ : ℂ) * Real.pi * Complex.I / (α : ℂ) =
      ((2 * (j₂ : ℝ) * Real.pi / α : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have hk_im : ((r : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (r : ℝ) := by
    rw [show (r : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * Real.pi * (r : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [Complex.add_im, h1, h2, hk_im] at him
  have hj₁r : -(m : ℝ) ≤ (j₁ : ℝ) ∧ (j₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj₁
  have hj₂r : -(m : ℝ) ≤ (j₂ : ℝ) ∧ (j₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj₂
  have hmul : (r : ℝ) * α = (j₁ : ℝ) - (j₂ : ℝ) := by
    field_simp [hα0.ne'] at him
    linarith [Real.pi_ne_zero]
  have hr_abs : |(r : ℝ)| < 1 := by
    have habs : |(r : ℝ)| * α = |(j₁ : ℝ) - (j₂ : ℝ)| := by
      rw [← abs_of_pos hα0, ← abs_mul, hmul]
    have hdiff : |(j₁ : ℝ) - (j₂ : ℝ)| < α := by
      rw [abs_lt]; constructor <;> linarith
    nlinarith
  have hri : |r| < 1 := by exact_mod_cast hr_abs
  have hr0 : r = 0 := by
    rcases le_or_gt 0 r with h0 | h0
    · rw [abs_of_nonneg h0] at hri; omega
    · rw [abs_of_neg h0] at hri; omega
  subst hr0
  simp only [Int.cast_zero, zero_mul, add_zero] at hr
  have hfac : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcast : (j₁ : ℂ) = (j₂ : ℂ) :=
    mul_left_cancel₀ hfac (by linear_combination (div_left_inj₀ hαc).mp hr)
  exact Int.cast_injective hcast

private lemma norm_one_add_lam_mul_exp_sq (lam θ : ℝ) :
    ‖(1 : ℂ) + (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      1 + 2 * lam * Real.cos θ + lam ^ 2 := by
  rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma one_add_two_lam_cos_nonneg {lam θ : ℝ} (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) :
    0 ≤ 1 + 2 * lam * Real.cos θ + lam ^ 2 := by
  have hcos := Real.neg_one_le_cos θ
  nlinarith [sq_nonneg (1 - lam)]

private lemma sum_rootsOfUnitySet_re_le_Icc {α lam : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re ≤
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2) := by
  rw [Complex.re_sum, rootsOfUnitySet_eq_image_Icc hlo hhi,
    Finset.sum_image (injOn_exp_Icc hlo hhi)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set θ : ℝ := 2 * (j : ℝ) * Real.pi / α
  have hexp_eq : Complex.exp (2 * (j : ℂ) * Real.pi * Complex.I / (α : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1; dsimp only [θ]; push_cast; ring
  rw [hexp_eq]
  set r : ℝ := ‖(1 : ℂ) + (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
  calc (((1 : ℂ) + (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^
          ((α * (k : ℝ) : ℝ) : ℂ)).re
      ≤ ‖((1 : ℂ) + (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^
          ((α * (k : ℝ) : ℝ) : ℂ)‖ := Complex.re_le_norm _
    _ = r ^ (α * (k : ℝ)) := Complex.norm_cpow_real _ _
    _ = (1 + 2 * lam * Real.cos θ + lam ^ 2) ^ (α * (k : ℝ) / 2) := by
        have hsq : r ^ 2 = 1 + 2 * lam * Real.cos θ + lam ^ 2 := norm_one_add_lam_mul_exp_sq lam θ
        have hbase_nn : 0 ≤ 1 + 2 * lam * Real.cos θ + lam ^ 2 :=
          one_add_two_lam_cos_nonneg hlam0.le hlam1
        have h1 : r = (1 + 2 * lam * Real.cos θ + lam ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← hsq, ← Real.rpow_natCast r, ← Real.rpow_mul (norm_nonneg _)]
          change r = r ^ ((2 : ℝ) * (1 / 2))
          norm_num
        rw [h1, ← Real.rpow_mul hbase_nn, one_div_mul_eq_div]

/-- Symmetric cosine-modulus upper bound on
$\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k}$ for
$\alpha > 2$ with $\alpha \notin \mathbb{N}$, $\lfloor \alpha \rfloor_+$ even, and
$\lambda \in (0, 1]$. -/
theorem norm_sum_rootsOfUnitySet_le_evenFloor {α lam : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (k : ℕ) :
    (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re ≤
      (1 + lam) ^ (α * (k : ℝ)) + 2 * ∑ j ∈ Finset.Icc 1 (⌊α⌋₊ / 2),
        (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2) := by
  obtain ⟨m, _, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  rw [natFloor_div_two_of_bounds hlo hhi]
  refine (sum_rootsOfUnitySet_re_le_Icc hlo hhi hlam0 hlam1 k).trans_eq ?_
  let g : ℤ → ℝ := fun j ↦
    (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2)
  have hsplit : (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g j) =
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (-1), g j) + g 0 + ∑ j ∈ Finset.Icc 1 (m : ℤ), g j := by
    have hdisj1 : Disjoint (Finset.Icc (-(m : ℤ)) 0) (Finset.Icc 1 (m : ℤ)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2; omega
    have hunion1 : Finset.Icc (-(m : ℤ)) (m : ℤ) =
        Finset.Icc (-(m : ℤ)) 0 ∪ Finset.Icc 1 (m : ℤ) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc (-(m : ℤ)) (-1)) {0} :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1; rw [Finset.mem_singleton] at hx2; omega
    have hunion2 : Finset.Icc (-(m : ℤ)) 0 = Finset.Icc (-(m : ℤ)) (-1) ∪ {0} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hunion1, Finset.sum_union hdisj1, hunion2, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hneg_sum : (∑ j ∈ Finset.Icc (-(m : ℤ)) (-1), g j) =
      ∑ j ∈ Finset.Icc 1 (m : ℤ), g j := by
    refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨-j, Finset.mem_Icc.mpr (by omega), neg_neg j⟩
    · intro j _
      dsimp only [g]
      have hcos : Real.cos (2 * ((-j : ℤ) : ℝ) * Real.pi / α) =
          Real.cos (2 * (j : ℝ) * Real.pi / α) := by
        rw [Int.cast_neg, show 2 * -(j : ℝ) * Real.pi / α = -(2 * (j : ℝ) * Real.pi / α) by ring,
          Real.cos_neg]
      rw [hcos]
  have hg0 : g 0 = (1 + lam) ^ (α * (k : ℝ)) := by
    dsimp only [g]
    rw [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      show 1 + 2 * lam * 1 + lam ^ 2 = (1 + lam) ^ 2 by ring, ← Real.rpow_natCast (1 + lam),
      ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring
  have hnat_sum : (∑ j ∈ Finset.Icc 1 (m : ℤ), g j) =
      ∑ j ∈ Finset.Icc 1 m,
        (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2) := by
    refine Finset.sum_bij (fun j _ ↦ j.toNat) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨(j : ℤ), Finset.mem_Icc.mpr (by omega), Int.toNat_natCast j⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hj_eq : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
        have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      dsimp only [g]; rw [hj_eq]
  rw [hsplit, hneg_sum, hg0, hnat_sum]
  ring

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even,
$\lambda \in [1/2, 1]$, and $k \ge 1$,
$\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k} \le
\alpha (1 + \lambda)^{\alpha k}$. -/
theorem sum_rootsOfUnitySet_le_of_half_le {α lam : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hlam_lo : 1 / 2 ≤ lam)
    (hlam_hi : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re ≤
      α * (1 + lam) ^ (α * (k : ℝ)) := by
  obtain ⟨m, hm0, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  have hlam0 : 0 < lam := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_ge : 1 ≤ α * (k : ℝ) / 2 := by nlinarith
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h1lam_sq_pos : 0 < (1 + lam) ^ 2 := by positivity
  have hpow_fac : ((1 + lam) ^ 2) ^ (α * (k : ℝ) / 2) = (1 + lam) ^ (α * (k : ℝ)) := by
    rw [← Real.rpow_natCast (1 + lam), ← Real.rpow_mul h1lam_pos.le]
    congr 1; push_cast; ring
  calc (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re
      ≤ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2) :=
        sum_rootsOfUnitySet_re_le_Icc hlo hhi hlam0 hlam_hi k
    _ ≤ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (1 + lam) ^ (α * (k : ℝ)) *
            ((1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) / (1 + lam) ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set x : ℝ := 1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2
        have hx_nn : 0 ≤ x := one_add_two_lam_cos_nonneg hlam0.le hlam_hi
        have hx_le : x ≤ (1 + lam) ^ 2 := by
          have := Real.cos_le_one (2 * (j : ℝ) * Real.pi / α)
          dsimp only [x]; nlinarith
        have hq_nn : 0 ≤ x / (1 + lam) ^ 2 := div_nonneg hx_nn h1lam_sq_pos.le
        have hq_le : x / (1 + lam) ^ 2 ≤ 1 := (div_le_one h1lam_sq_pos).mpr hx_le
        have hx_eq : x ^ (α * (k : ℝ) / 2) =
            (1 + lam) ^ (α * (k : ℝ)) * (x / (1 + lam) ^ 2) ^ (α * (k : ℝ) / 2) := by
          rw [← hpow_fac, ← Real.mul_rpow h1lam_sq_pos.le hq_nn,
            mul_div_cancel₀ _ h1lam_sq_pos.ne']
        rw [hx_eq]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hq_nn hq_le hexp_ge)
          (Real.rpow_nonneg h1lam_pos.le _)
    _ = (1 + lam) ^ (α * (k : ℝ)) / (1 + lam) ^ 2 *
          ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ (1 + lam) ^ (α * (k : ℝ)) / (1 + lam) ^ 2 * (α * (1 + lam) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_add_two_cos_le hm0 hlo hhi hlam_lo hlam_hi)
          (div_nonneg (Real.rpow_nonneg h1lam_pos.le _) h1lam_sq_pos.le)
    _ = α * (1 + lam) ^ (α * (k : ℝ)) := by
        field_simp [h1lam_sq_pos.ne']

/-! ### Comparison function `evenFloorLhs` on $(0, 1/2)$ -/

/-- Auxiliary comparison difference on $(0, 1/2)$:
$2 \sum_{j=1}^{\lfloor \alpha \rfloor_+ / 2}
(1 + 2\lambda \cos(2j\pi/\alpha) + \lambda^2)^{\alpha k/2}
+ (1 - \alpha)(1 + \lambda)^{\alpha k} - \frac{\alpha \sin(\alpha\pi)}{\pi}
\int_0^{1/\lambda} \frac{s^{\alpha - 1}(1 - \lambda s)^{\alpha k}}{D_\alpha(s)}\,ds$. -/
noncomputable def evenFloorLhs (α : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  2 * (∑ j ∈ Finset.Icc 1 (⌊α⌋₊ / 2),
      (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2)) +
    (1 - α) * (1 + lam) ^ (α * (k : ℝ)) -
    (α * Real.sin (α * Real.pi) / Real.pi) *
      ∫ s in (0 : ℝ)..(1 / lam),
        s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s

/-- Definitional unfolding of `evenFloorLhs`. -/
theorem evenFloorLhs_def (α : ℝ) (k : ℕ) (lam : ℝ) :
    evenFloorLhs α k lam =
      2 * (∑ j ∈ Finset.Icc 1 (⌊α⌋₊ / 2),
          (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (α * (k : ℝ) / 2)) +
        (1 - α) * (1 + lam) ^ (α * (k : ℝ)) -
        (α * Real.sin (α * Real.pi) / Real.pi) *
          ∫ s in (0 : ℝ)..(1 / lam),
            s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s := by rfl

private lemma hasDerivAt_cosQuad_rpow {lam c q : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hc : -1 ≤ c) :
    HasDerivAt (fun x : ℝ ↦ (1 + 2 * x * c + x ^ 2) ^ (q / 2))
      (q * (c + lam) * (1 + 2 * lam * c + lam ^ 2) ^ (q / 2 - 1)) lam := by
  have hbase_pos : 0 < 1 + 2 * lam * c + lam ^ 2 := by
    nlinarith [sq_nonneg (1 - lam)]
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x * c + x ^ 2) (2 * c + 2 * lam) lam := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x * c) (2 * c) lam := by
      simpa using ((hasDerivAt_id lam).const_mul (2 : ℝ) |>.mul_const c).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * lam) lam := by
      simpa using hasDerivAt_pow 2 lam
    exact h1.add h2
  exact (hpoly.rpow_const (Or.inl hbase_pos.ne')).congr_deriv (by ring)

private lemma integrableOn_indicator_evenFloor {α lam β γ : ℝ} (hα : 0 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hlam0 : 0 < lam)
    (hbase : IntegrableOn (fun s : ℝ ↦ s ^ β / evenFloorDenom α s) (Ioi 0))
    (hγ : 0 ≤ γ) :
    IntegrableOn ((Iic (1 / lam)).indicator
      (fun t : ℝ ↦ t ^ β * (1 - lam * t) ^ γ / evenFloorDenom α t)) (Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t ^ β * (1 - lam * t) ^ γ / evenFloorDenom α t)
      (Ioc 0 (1 / lam)) := fun t ht ↦
    (((continuousAt_id.rpow_const (Or.inl ht.1.ne')).continuousWithinAt).mul
      ((continuousWithinAt_const.sub
        (continuousWithinAt_const.mul continuousWithinAt_id)).rpow_const (Or.inr hγ))).div
      ((continuousOn_evenFloorDenom_Ici hα t ht.1.le).mono fun _ hx ↦ hx.1.le)
      (evenFloorDenom_pos hα hnotint heven ht.1.le).ne'
  have hmeas : AEStronglyMeasurable
      ((Iic (1 / lam)).indicator
        (fun t : ℝ ↦ t ^ β * (1 - lam * t) ^ γ / evenFloorDenom α t))
      (volume.restrict (Ioi 0)) := by
    refine (aestronglyMeasurable_indicator_iff measurableSet_Iic).mpr ?_
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  refine hbase.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hden_pos := evenFloorDenom_pos hα hnotint heven hs.le
  by_cases hs_le : s ≤ 1 / lam
  · rw [indicator_of_mem hs_le]
    have h0 : 0 ≤ 1 - lam * s := by have := (le_div_iff₀' hlam0).mp hs_le; linarith
    have hpow_le : (1 - lam * s) ^ γ ≤ 1 :=
      Real.rpow_le_one h0 (by nlinarith [mul_pos hlam0 hs]) hγ
    rw [Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg h0 _)) hden_pos.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) hpow_le) hden_pos.le
  · rw [indicator_of_notMem hs_le, norm_zero]
    exact div_nonneg (Real.rpow_nonneg hs.le _) hden_pos.le

private lemma hasDerivAt_evenFloorScaled_pointwise {α q t x : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hq : 2 < q) (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt
      (fun lam : ℝ ↦ (Iic (1 / lam)).indicator
        (fun s : ℝ ↦ s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) t)
      ((Iic (1 / x)).indicator
        (fun s : ℝ ↦ -(q * s ^ α * (1 - x * s) ^ (q - 1) / evenFloorDenom α s)) t) x := by
  have hα0 : 0 < α := by linarith
  have hden_pos := evenFloorDenom_pos hα0 hnotint heven ht.le
  rcases lt_trichotomy x (1 / t) with hlt | rfl | hgt
  · have hmem : t ≤ 1 / x := (le_div_iff₀' hx).mpr
      ((mul_lt_mul_of_pos_right hlt ht).le.trans_eq (div_mul_cancel₀ _ ht.ne'))
    rw [indicator_of_mem hmem]
    have hev : (fun lam : ℝ ↦ (Iic (1 / lam)).indicator
        (fun s : ℝ ↦ s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) t) =ᶠ[𝓝 x]
        (fun lam : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t) := by
      filter_upwards [Ioo_mem_nhds (half_lt_self hx) hlt] with lam hlam
      have hlam_pos : 0 < lam := (half_pos hx).trans hlam.1
      have hlam_le : t ≤ 1 / lam := (le_div_iff₀' hlam_pos).mpr
        ((mul_lt_mul_of_pos_right hlam.2 ht).le.trans_eq (div_mul_cancel₀ _ ht.ne'))
      exact indicator_of_mem hlam_le _
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1xt : 0 < 1 - x * t := by
      have := (lt_div_iff₀ ht).mp hlt; linarith
    have hd_sub : HasDerivAt (fun lam : ℝ ↦ 1 - lam * t) (-t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).const_sub (1 : ℝ)
    have hd_pow : HasDerivAt (fun lam : ℝ ↦ (1 - lam * t) ^ q)
        (q * (1 - x * t) ^ (q - 1) * (-t)) x :=
      (hd_sub.rpow_const (Or.inl h1xt.ne')).congr_deriv (by ring)
    have hd_full : HasDerivAt
        (fun lam : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t)
        (t ^ (α - 1) * (q * (1 - x * t) ^ (q - 1) * (-t)) / evenFloorDenom α t) x :=
      (hd_pow.const_mul (t ^ (α - 1))).div_const (evenFloorDenom α t)
    refine hd_full.congr_deriv ?_
    have ht_pow : t ^ (α - 1) * t = t ^ α := by
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    calc t ^ (α - 1) * (q * (1 - x * t) ^ (q - 1) * -t) / evenFloorDenom α t
        = -(q * (t ^ (α - 1) * t) * (1 - x * t) ^ (q - 1) / evenFloorDenom α t) := by ring
      _ = -(q * t ^ α * (1 - x * t) ^ (q - 1) / evenFloorDenom α t) := by rw [ht_pow]
  · have hmem : t ≤ 1 / (1 / t) := by rw [one_div_one_div]
    rw [indicator_of_mem hmem, one_div_mul_cancel ht.ne', sub_self,
      Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero, zero_div, neg_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have h0_val : (Iic (1 / (1 / t))).indicator
        (fun s : ℝ ↦ s ^ (α - 1) * (1 - (1 / t) * s) ^ q / evenFloorDenom α s) t = 0 := by
      rw [indicator_of_mem hmem, one_div_mul_cancel ht.ne', sub_self,
        Real.zero_rpow (by linarith : q ≠ 0), mul_zero, zero_div]
    have hslope_eq : slope (fun lam : ℝ ↦ (Iic (1 / lam)).indicator
          (fun s : ℝ ↦ s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) t) (1 / t) =
        fun y : ℝ ↦ ((Iic (1 / y)).indicator
          (fun s : ℝ ↦ s ^ (α - 1) * (1 - y * s) ^ q / evenFloorDenom α s) t) / (y - 1 / t) := by
      ext y
      rw [slope_def_field, h0_val, sub_zero]
    rw [hslope_eq]
    set C : ℝ := t ^ (α - 1 + q) / evenFloorDenom α t
    have hlim : Tendsto (fun y : ℝ ↦ C * |y - 1 / t| ^ (q - 1)) (𝓝[≠] (1 / t)) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ ↦ C * |y - 1 / t| ^ (q - 1)) (1 / t) :=
        continuousAt_const.mul
          (((continuousAt_id.sub continuousAt_const).norm).rpow_const
            (Or.inr (by linarith : 0 ≤ q - 1)))
      have hval : C * |(1 / t) - 1 / t| ^ (q - 1) = 0 := by
        rw [sub_self, abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero]
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    have hnhds : Ioi (0 : ℝ) ∈ 𝓝[≠] (1 / t) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (one_div_pos.mpr ht))
    filter_upwards [self_mem_nhdsWithin, hnhds] with y hy_ne hy_pos
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt'
    · have hy_le : t ≤ 1 / y := (le_div_iff₀' hy_pos).mpr
        ((mul_lt_mul_of_pos_right hlt ht).le.trans_eq (div_mul_cancel₀ _ ht.ne'))
      rw [indicator_of_mem hy_le]
      have hdiff_pos : 0 < 1 / t - y := sub_pos.mpr hlt
      have h1yt : 1 - y * t = t * (1 / t - y) := by
        rw [mul_sub, mul_one_div_cancel ht.ne', mul_comm y t]
      rw [Real.norm_eq_abs, abs_div, abs_of_neg (sub_neg.mpr hlt), neg_sub,
        abs_of_nonneg (div_nonneg
          (mul_nonneg (Real.rpow_nonneg ht.le _)
            (Real.rpow_nonneg (h1yt ▸ mul_nonneg ht.le hdiff_pos.le) _)) hden_pos.le),
        h1yt, Real.mul_rpow ht.le hdiff_pos.le]
      have hpow_split : (1 / t - y) ^ q = (1 / t - y) * (1 / t - y) ^ (q - 1) := by
        rw [← Real.rpow_one_add' hdiff_pos.le (by linarith : 1 + (q - 1) ≠ 0), add_sub_cancel]
      rw [hpow_split]
      have hrpow_add : t ^ (α - 1) * t ^ q = t ^ (α - 1 + q) :=
        (Real.rpow_add ht _ _).symm
      have h1ty_ne : 1 - t * y ≠ 0 := by
        have : t * y < 1 := (lt_div_iff₀' ht).mp hlt
        linarith
      dsimp only [C]
      rw [← mul_assoc (t ^ (α - 1)), hrpow_add]
      field_simp [hdiff_pos.ne', hden_pos.ne', h1ty_ne]
      linarith
    · have hy_nle : ¬ t ≤ 1 / y := not_le.mpr
        ((div_lt_iff₀' hy_pos).mpr
          ((div_mul_cancel₀ _ ht.ne').symm.trans_lt (mul_lt_mul_of_pos_right hgt' ht)))
      rw [indicator_of_notMem hy_nle, zero_div, norm_zero]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hden_pos.le)
        (Real.rpow_nonneg (abs_nonneg _) _)
  · have hnmem : ¬ t ≤ 1 / x := not_le.mpr
      ((div_lt_iff₀' hx).mpr
        ((div_mul_cancel₀ _ ht.ne').symm.trans_lt (mul_lt_mul_of_pos_right hgt ht)))
    rw [indicator_of_notMem (f := fun s ↦ -(q * s ^ α * (1 - x * s) ^ (q - 1) / evenFloorDenom α s))
      hnmem]
    have hev : (fun lam : ℝ ↦ (Iic (1 / lam)).indicator
        (fun s : ℝ ↦ s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) t) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with lam hlam
      have hlam_pos : 0 < lam := (one_div_pos.mpr ht).trans hlam
      have hlam_nle : ¬ t ≤ 1 / lam := not_le.mpr
        ((div_lt_iff₀' hlam_pos).mpr
          ((div_mul_cancel₀ _ ht.ne').symm.trans_lt (mul_lt_mul_of_pos_right hlam ht)))
      exact indicator_of_notMem hlam_nle _
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_evenFloorScaledIntegral {α q lam : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hq : 2 < q) (hlam0 : 0 < lam) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(1 / x),
        s ^ (α - 1) * (1 - x * s) ^ q / evenFloorDenom α s)
      (-(q * ∫ s in (0 : ℝ)..(1 / lam),
        s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s)) lam := by
  have hα0 : 0 < α := by linarith
  have hint_sub : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / evenFloorDenom α s) (Ioi 0) :=
    integrableOn_rpow_sub_one_div_evenFloorDenom hα0 hnotint heven
  have hint_top : IntegrableOn (fun s : ℝ ↦ s ^ α / evenFloorDenom α s) (Ioi 0) :=
    integrableOn_rpow_div_evenFloorDenom (by linarith) hnotint heven
  let F : ℝ → ℝ → ℝ := fun x t ↦
    (Iic (1 / x)).indicator
      (fun s : ℝ ↦ s ^ (α - 1) * (1 - x * s) ^ q / evenFloorDenom α s) t
  let F' : ℝ → ℝ → ℝ := fun x t ↦
    (Iic (1 / x)).indicator
      (fun s : ℝ ↦ -(q * s ^ α * (1 - x * s) ^ (q - 1) / evenFloorDenom α s)) t
  have hF_meas : ∀ᶠ x in 𝓝 lam, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := by
    filter_upwards [Ioi_mem_nhds hlam0] with x hx
    exact (integrableOn_indicator_evenFloor hα0 hnotint heven hx hint_sub
      (hγ := (by linarith : 0 ≤ q))).1
  have hF_int : Integrable (F lam) (volume.restrict (Ioi 0)) :=
    integrableOn_indicator_evenFloor hα0 hnotint heven hlam0 hint_sub (hγ := (by linarith : 0 ≤ q))
  have hF'_int : Integrable (F' lam) (volume.restrict (Ioi 0)) := by
    have hpos_int := integrableOn_indicator_evenFloor hα0 hnotint heven hlam0 hint_top
      (hγ := (by linarith : 0 ≤ q - 1))
    refine ((hpos_int.const_mul q).neg).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [F', Pi.neg_apply, Set.indicator_apply, Set.mem_Iic]
    split_ifs <;> ring
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x ∈ Ioi (0 : ℝ),
      ‖F' x t‖ ≤ q * (t ^ α / evenFloorDenom α t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hden_pos := evenFloorDenom_pos hα0 hnotint heven ht.le
    dsimp only [F']
    by_cases ht_le : t ≤ 1 / x
    · rw [indicator_of_mem ht_le, norm_neg, Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _))
          (Real.rpow_nonneg (by have := (le_div_iff₀' hx).mp ht_le; linarith) _)) hden_pos.le)]
      have h0 : 0 ≤ 1 - x * t := by have := (le_div_iff₀' hx).mp ht_le; linarith
      have hpow_le : (1 - x * t) ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one h0 (by nlinarith [mul_pos hx ht]) (by linarith)
      calc q * t ^ α * (1 - x * t) ^ (q - 1) / evenFloorDenom α t
          ≤ q * t ^ α * 1 / evenFloorDenom α t :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le
                (mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _)))
              hden_pos.le
        _ = q * (t ^ α / evenFloorDenom α t) := by ring
    · rw [indicator_of_notMem ht_le, norm_zero]
      exact mul_nonneg (by linarith) (div_nonneg (Real.rpow_nonneg ht.le _) hden_pos.le)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ F u t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact hasDerivAt_evenFloorScaled_pointwise hα hnotint heven hq ht hx
  obtain ⟨_, hd_set⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hlam0)
    hF_meas hF_int hF'_int.aestronglyMeasurable hbound (hint_top.const_mul q) hdiff
  have hev_eq : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(1 / x),
      s ^ (α - 1) * (1 - x * s) ^ q / evenFloorDenom α s) =ᶠ[𝓝 lam]
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), F x t) := by
    filter_upwards [Ioi_mem_nhds hlam0] with x hx
    dsimp only [F]
    have hx1 : 0 ≤ 1 / x := one_div_nonneg.mpr hx.le
    rw [intervalIntegral.integral_of_le hx1,
      ← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
      integral_indicator measurableSet_Iic]
  refine (hd_set.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have heq_fn : F' lam = fun t : ℝ ↦ -(q * ((Iic (1 / lam)).indicator
      (fun s : ℝ ↦ s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s) t)) := by
    ext t
    simp only [F', Set.indicator_apply, Set.mem_Iic]
    split_ifs <;> ring
  have hlam1 : 0 ≤ 1 / lam := one_div_nonneg.mpr hlam0.le
  rw [heq_fn, integral_neg, integral_const_mul, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hlam1]

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even, and
$k \ge 1$, the function `evenFloorLhs α k` is strictly decreasing on $(0, 1/2)$. -/
theorem strictAntiOn_evenFloorLhs {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (evenFloorLhs α k) (Set.Ioo 0 (1 / 2)) := by
  obtain ⟨m, hm0, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  have hα0 : 0 < α := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set q : ℝ := α * (k : ℝ)
  have hq : 2 < q := by dsimp only [q]; nlinarith
  have hsin_pos : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos_of_even_natFloor hα0 hnotint heven
  have hC0_pos : 0 < α * Real.sin (α * Real.pi) / Real.pi := by positivity
  let f' : ℝ → ℝ := fun lam ↦
    2 * (∑ j ∈ Finset.Icc 1 (⌊α⌋₊ / 2),
        q * (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) *
          (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1)) +
      (1 - α) * (q * (1 + lam) ^ (q - 1)) +
      (α * Real.sin (α * Real.pi) / Real.pi) *
        (q * ∫ s in (0 : ℝ)..(1 / lam),
          s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s)
  have hderiv : ∀ lam ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (evenFloorLhs α k) (f' lam) lam := by
    intro lam hlam
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (⌊α⌋₊ / 2),
          (1 + 2 * x * Real.cos (2 * (j : ℝ) * Real.pi / α) + x ^ 2) ^ (q / 2))
        (∑ j ∈ Finset.Icc 1 (⌊α⌋₊ / 2),
          q * (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) *
            (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1)) lam :=
      HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_cosQuad_rpow hlam.1.le (by linarith [hlam.2]) (Real.neg_one_le_cos _)
    have hpow1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ q) (q * (1 + lam) ^ (q - 1)) lam := by
      simpa using ((hasDerivAt_id lam).const_add (1 : ℝ)).rpow_const
        (Or.inl (by linarith [hlam.1] : 1 + lam ≠ 0))
    have hint := hasDerivAt_evenFloorScaledIntegral hα hnotint heven hq hlam.1
    have hcomb := ((hsum.const_mul 2).add (hpow1.const_mul (1 - α))).sub
      (hint.const_mul (α * Real.sin (α * Real.pi) / Real.pi))
    refine hcomb.congr_deriv ?_
    dsimp only [f']
    ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioo 0 (1 / 2)) ?_ ?_ ?_
  · exact fun lam hlam ↦ (hderiv lam hlam).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun lam hlam ↦ (hderiv lam hlam).hasDerivWithinAt
  · rw [interior_Ioo]
    intro lam hlam
    dsimp only [f']
    rw [natFloor_div_two_of_bounds hlo hhi]
    have h1lam_pos : 0 < 1 + lam := by linarith [hlam.1]
    have h1lam_ge1 : 1 ≤ (1 + lam) ^ (q - 1) :=
      Real.one_le_rpow (by linarith [hlam.1]) (by linarith)
    have hsum_le :
        (∑ j ∈ Finset.Icc 1 m,
          q * (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) *
            (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1)) ≤
        q * (⌊α / 3⌋ : ℝ) * (1 + lam) ^ (q - 1) := by
      let term : ℕ → ℝ := fun j ↦
        q * (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) *
          (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1)
      let bound : ℕ → ℝ := fun j ↦
        if (j : ℝ) ≤ α / 3 then q * (1 + lam) ^ (q - 1) else 0
      have hterm_le : ∀ j ∈ Finset.Icc 1 m, term j ≤ bound j := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        dsimp only [term, bound]
        split_ifs with hle
        · have hcos_le : Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ≤ 1 + lam := by
            linarith [Real.cos_le_one (2 * (j : ℝ) * Real.pi / α)]
          have hquad_nn : 0 ≤ 1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2 :=
            one_add_two_lam_cos_nonneg hlam.1.le (by linarith [hlam.2])
          have hquad_le : 1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2 ≤
              (1 + lam) ^ 2 := by
            have := Real.cos_le_one (2 * (j : ℝ) * Real.pi / α); nlinarith [hlam.1]
          have hrpow_le :
              (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1) ≤
              (1 + lam) ^ (q - 2) := by
            calc _ ≤ ((1 + lam) ^ 2) ^ (q / 2 - 1) :=
                  Real.rpow_le_rpow hquad_nn hquad_le (by linarith)
              _ = (1 + lam) ^ (q - 2) := by
                  rw [← Real.rpow_natCast (1 + lam), ← Real.rpow_mul h1lam_pos.le]
                  congr 1; push_cast; ring
          rcases le_or_gt (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) 0 with hneg | hpos
          · have : q * (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) *
                (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg)
                (Real.rpow_nonneg hquad_nn _)
            exact this.trans (by positivity)
          · calc q * (Real.cos (2 * (j : ℝ) * Real.pi / α) + lam) *
                  (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2) ^ (q / 2 - 1)
                ≤ q * (1 + lam) * (1 + lam) ^ (q - 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hcos_le (by linarith)) hrpow_le
                    (Real.rpow_nonneg hquad_nn _) (by positivity)
              _ = q * (1 + lam) ^ (q - 1) := by
                  rw [mul_assoc, ← Real.rpow_one_add' h1lam_pos.le (by linarith : 1 + (q - 2) ≠ 0)]
                  congr 2; ring
        · rw [not_le] at hle
          have hjm : (j : ℝ) ≤ α / 2 := by
            have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.2
            linarith
          have hcos_neg := cos_two_pi_mul_div_add_lt_zero hα0 hlam.2 hjm hle
          have hquad_nn : 0 ≤ 1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2 :=
            one_add_two_lam_cos_nonneg hlam.1.le (by linarith [hlam.2])
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_neg.le)
            (Real.rpow_nonneg hquad_nn _)
      have hcard_eq :
          (((Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3)).card : ℝ) = (⌊α / 3⌋ : ℝ) := by
        have hsub : (Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3) =
            Finset.Icc 1 ⌊α / 3⌋₊ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨fun ⟨⟨hj1, _⟩, hj2⟩ ↦ ⟨hj1, (Nat.le_floor_iff (by positivity)).mpr hj2⟩,
            fun ⟨hj1, hj2⟩ ↦ ⟨⟨hj1, ?_⟩, (Nat.le_floor_iff (by positivity)).mp hj2⟩⟩
          have hfl_le : (⌊α / 3⌋₊ : ℝ) ≤ α / 3 := Nat.floor_le (by positivity)
          have hfl_lt : (⌊α / 3⌋₊ : ℝ) < (m : ℝ) + 1 := by linarith
          have hfl_lt_nat : ⌊α / 3⌋₊ < m + 1 := by exact_mod_cast hfl_lt
          omega
        have hnat : ((Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3)).card = ⌊α / 3⌋₊ := by
          rw [hsub, Nat.card_Icc]; omega
        rw [hnat]
        have hfl_int : ⌊α / 3⌋ = (⌊α / 3⌋₊ : ℤ) := Int.floor_eq_iff.mpr
          ⟨by exact_mod_cast Nat.floor_le (by positivity : 0 ≤ α / 3),
           by exact_mod_cast Nat.lt_floor_add_one (α / 3)⟩
        rw [hfl_int, Int.cast_natCast]
      calc ∑ j ∈ Finset.Icc 1 m, term j
          ≤ ∑ j ∈ Finset.Icc 1 m, bound j := Finset.sum_le_sum hterm_le
        _ = (((Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3)).card : ℝ) *
              (q * (1 + lam) ^ (q - 1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = q * (⌊α / 3⌋ : ℝ) * (1 + lam) ^ (q - 1) := by
            rw [hcard_eq]; ring
    have hint_le :
        (α * Real.sin (α * Real.pi) / Real.pi) *
          (q * ∫ s in (0 : ℝ)..(1 / lam),
            s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s) ≤
        q * (1 + lam) ^ (q - 1) := by
      have hint_top_int : IntegrableOn (fun s : ℝ ↦ s ^ α / evenFloorDenom α s) (Ioi 0) :=
        integrableOn_rpow_div_evenFloorDenom (by linarith) hnotint heven
      have h_int_bound :
          (∫ s in (0 : ℝ)..(1 / lam),
            s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s) ≤
          ∫ s in Ioi (0 : ℝ), s ^ α / evenFloorDenom α s := by
        have hlam1 : 0 ≤ 1 / lam := one_div_nonneg.mpr hlam.1.le
        rw [intervalIntegral.integral_of_le hlam1]
        calc (∫ s in Ioc (0 : ℝ) (1 / lam),
              s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s)
            ≤ ∫ s in Ioc (0 : ℝ) (1 / lam), s ^ α / evenFloorDenom α s := by
              refine setIntegral_mono_on
                (((integrableOn_indicator_evenFloor hα0 hnotint heven hlam.1 hint_top_int
                  (hγ := (by linarith : 0 ≤ q - 1))).mono_set Ioc_subset_Ioi_self).congr_fun
                  (fun s hs ↦ indicator_of_mem hs.2 _) measurableSet_Ioc)
                (hint_top_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ ?_
              have hden_pos := evenFloorDenom_pos hα0 hnotint heven hs.1.le
              have h0 : 0 ≤ 1 - lam * s := by have := (le_div_iff₀' hlam.1).mp hs.2; linarith
              have hpow_le : (1 - lam * s) ^ (q - 1) ≤ 1 :=
                Real.rpow_le_one h0 (by nlinarith [mul_pos hlam.1 hs.1]) (by linarith)
              exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) hpow_le) hden_pos.le
          _ ≤ ∫ s in Ioi (0 : ℝ), s ^ α / evenFloorDenom α s := by
              refine setIntegral_mono_set hint_top_int ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              exact div_nonneg (Real.rpow_nonneg hs.le _)
                (evenFloorDenom_pos hα0 hnotint heven hs.le).le
      have h_sin_prod :
          (α * Real.sin (α * Real.pi) / Real.pi) *
            (∫ s in Ioi (0 : ℝ), s ^ α / evenFloorDenom α s) < 1 := by
        simp_rw [evenFloorDenom_def]
        rw [integral_rpow_div_evenFloorDenom hα hnotint heven]
        have hsin_d_ne : Real.sin (((α + 1) / α) * Real.pi) ≠ 0 := by
          have hsub : ((α + 1) / α) * Real.pi - Real.pi = Real.pi / α := by
            field_simp [hα0.ne']; ring
          have hsin_pos' : 0 < Real.sin (Real.pi / α) :=
            Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hα0)
              (div_lt_self Real.pi_pos (by linarith : 1 < α))
          have hsin_eq : Real.sin (((α + 1) / α) * Real.pi - Real.pi) =
              -Real.sin (((α + 1) / α) * Real.pi) := Real.sin_sub_pi _
          rw [hsub] at hsin_eq
          linarith
        have hid : (α * Real.sin (α * Real.pi) / Real.pi) *
            (Real.pi * Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) /
              (α * Real.sin (α * Real.pi) * Real.sin (((α + 1) / α) * Real.pi))) =
            Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) /
              Real.sin (((α + 1) / α) * Real.pi) := by
          field_simp [hα0.ne', hsin_pos.ne', Real.pi_ne_zero, hsin_d_ne]
        rw [hid]
        exact sin_evenFloor_div_sin_lt_one hα hnotint heven
      calc (α * Real.sin (α * Real.pi) / Real.pi) *
            (q * ∫ s in (0 : ℝ)..(1 / lam),
              s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s)
          = q * ((α * Real.sin (α * Real.pi) / Real.pi) *
              ∫ s in (0 : ℝ)..(1 / lam),
                s ^ α * (1 - lam * s) ^ (q - 1) / evenFloorDenom α s) := by ring
        _ ≤ q * ((α * Real.sin (α * Real.pi) / Real.pi) *
              ∫ s in Ioi (0 : ℝ), s ^ α / evenFloorDenom α s) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_int_bound hC0_pos.le) (by linarith)
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left h_sin_prod.le (by linarith)
        _ ≤ q * (1 + lam) ^ (q - 1) := mul_le_mul_of_nonneg_left h1lam_ge1 (by linarith)
    have hcoeff_neg := two_mul_floor_div_three_add_two_sub_lt_zero hα hnotint heven
    have hcombine :
        2 * (q * (⌊α / 3⌋ : ℝ) * (1 + lam) ^ (q - 1)) + (1 - α) * (q * (1 + lam) ^ (q - 1)) +
          q * (1 + lam) ^ (q - 1) =
        q * (1 + lam) ^ (q - 1) * (2 * (⌊α / 3⌋ : ℝ) + 2 - α) := by ring
    have hneg : q * (1 + lam) ^ (q - 1) * (2 * (⌊α / 3⌋ : ℝ) + 2 - α) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hcoeff_neg
    linarith

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even, and
$k \ge 1$, the function `evenFloorLhs α k` is antitone on $(0, 1/2)$. -/
theorem antitoneOn_evenFloorLhs {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) {k : ℕ} (hk : 1 ≤ k) :
    AntitoneOn (evenFloorLhs α k) (Set.Ioo 0 (1 / 2)) :=
  (strictAntiOn_evenFloorLhs hα hnotint heven hk).antitoneOn

/-! ### Small-$\lambda$ asymptotics and positivity of `evenFloorLhs` on $(0, 1/2)$ -/

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even, and
$k \ge 1$, `evenFloorLhs α k lam < 0` for all sufficiently small $\lambda > 0$. -/
theorem eventually_evenFloorLhs_lt_zero {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ lam in nhdsWithin 0 (Set.Ioi 0), evenFloorLhs α k lam < 0 := by
  obtain ⟨m, hm0, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  have hα0 : 0 < α := by linarith
  have hk0 : 0 < k := by omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set q : ℝ := α * (k : ℝ)
  have hq : 2 < q := by dsimp only [q]; nlinarith
  have hsin_pos : 0 < Real.sin (α * Real.pi) := sin_mul_pi_pos_of_even_natFloor hα0 hnotint heven
  have hceil_eq : (⌈α⌉ : ℝ) = 2 * (m : ℝ) + 1 := by
    have hc : ⌈α⌉ = 2 * (m : ℤ) + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hc]; push_cast; ring
  let c : ℕ → ℝ := fun j ↦ Real.cos (2 * (j : ℝ) * Real.pi / α)
  set S_sin : ℝ :=
    Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) / Real.sin (((α + 1) / α) * Real.pi)
  set L : ℝ := q * (2 * (∑ j ∈ Finset.Icc 1 m, c j) + (1 - α) + S_sin)
  have hL_neg : L < 0 := by
    have hcos_sum_le : (∑ j ∈ Finset.Icc 1 m, c j) ≤ (⌊α / 3⌋ : ℝ) := by
      let b : ℕ → ℝ := fun j ↦ if (j : ℝ) ≤ α / 3 then 1 else 0
      have hterm : ∀ j ∈ Finset.Icc 1 m, c j ≤ b j := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        dsimp only [c, b]
        split_ifs with hle
        · exact Real.cos_le_one _
        · rw [not_le] at hle
          have hjm : (j : ℝ) ≤ α / 2 := by
            have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.2
            linarith
          have hneg := cos_two_pi_mul_div_add_lt_zero hα0 (by norm_num : (0 : ℝ) < 1 / 2) hjm hle
          linarith
      have hcard_eq :
          (((Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3)).card : ℝ) = (⌊α / 3⌋ : ℝ) := by
        have hsub : (Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3) =
            Finset.Icc 1 ⌊α / 3⌋₊ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨fun ⟨⟨hj1, _⟩, hj2⟩ ↦ ⟨hj1, (Nat.le_floor_iff (by positivity)).mpr hj2⟩,
            fun ⟨hj1, hj2⟩ ↦ ⟨⟨hj1, ?_⟩, (Nat.le_floor_iff (by positivity)).mp hj2⟩⟩
          have hfl_le : (⌊α / 3⌋₊ : ℝ) ≤ α / 3 := Nat.floor_le (by positivity)
          have hfl_lt : (⌊α / 3⌋₊ : ℝ) < (m : ℝ) + 1 := by linarith
          have hfl_lt_nat : ⌊α / 3⌋₊ < m + 1 := by exact_mod_cast hfl_lt
          omega
        have hnat : ((Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3)).card = ⌊α / 3⌋₊ := by
          rw [hsub, Nat.card_Icc]; omega
        rw [hnat]
        have hfl_int : ⌊α / 3⌋ = (⌊α / 3⌋₊ : ℤ) := Int.floor_eq_iff.mpr
          ⟨by exact_mod_cast Nat.floor_le (by positivity : 0 ≤ α / 3),
           by exact_mod_cast Nat.lt_floor_add_one (α / 3)⟩
        rw [hfl_int, Int.cast_natCast]
      calc ∑ j ∈ Finset.Icc 1 m, c j
          ≤ ∑ j ∈ Finset.Icc 1 m, b j := Finset.sum_le_sum hterm
        _ = (((Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℝ) ≤ α / 3)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (⌊α / 3⌋ : ℝ) := hcard_eq
    have hlin := evenFloor_linearCoeff_lt_zero hα hnotint heven
    dsimp only [L, S_sin]
    nlinarith
  have ho_cos : (fun lam : ℝ ↦
      2 * (∑ j ∈ Finset.Icc 1 m, (1 + 2 * lam * c j + lam ^ 2) ^ (q / 2)) -
        (2 * (m : ℝ) + (2 * q * ∑ j ∈ Finset.Icc 1 m, c j) * lam)) =o[𝓝[>] (0 : ℝ)] id := by
    have h_each : ∀ j ∈ Finset.Icc 1 m,
        (fun lam : ℝ ↦
          (1 + 2 * lam * c j + lam ^ 2) ^ (q / 2) - (1 + q * c j * lam)) =o[𝓝[>] (0 : ℝ)]
          id := fun j _ ↦ by
      have hd := hasDerivAt_cosQuad_rpow (lam := 0) (c := c j) (q := q) le_rfl zero_lt_one
        (Real.neg_one_le_cos _)
      simp only [mul_zero, add_zero, zero_pow two_ne_zero] at hd
      have ho := hd.isLittleO.mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine ho.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ by simp)
      simp only [sub_zero, smul_eq_mul]
      ring_nf
      simp only [Real.one_rpow]
      ring
    have hsum_o : (fun lam : ℝ ↦ ∑ j ∈ Finset.Icc 1 m,
        ((1 + 2 * lam * c j + lam ^ 2) ^ (q / 2) - (1 + q * c j * lam))) =o[𝓝[>] (0 : ℝ)] id :=
      (Asymptotics.IsLittleO.sum h_each).congr'
        (Eventually.of_forall fun lam ↦ Finset.sum_apply lam _ _)
        (Eventually.of_forall fun _ ↦ rfl)
    refine (hsum_o.const_mul_left 2).congr' (Eventually.of_forall fun lam ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have ho_pow : (fun lam : ℝ ↦
      (1 - α) * (1 + lam) ^ q - ((1 - α) + (1 - α) * q * lam)) =o[𝓝[>] (0 : ℝ)] id := by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - α) * (1 + x) ^ q) ((1 - α) * q) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ q) q 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).rpow_const
          (Or.inl (by norm_num : (1 : ℝ) + id 0 ≠ 0))
      exact (h1.const_mul (1 - α)).congr_deriv (by ring)
    have ho := hd.isLittleO.mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine ho.congr' (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun lam ↦ by simp)
    simp only [add_zero, Real.one_rpow, mul_one, sub_zero, smul_eq_mul]
    ring
  have ho_int : (fun lam : ℝ ↦
      (α * Real.sin (α * Real.pi) / Real.pi) *
        (∫ s in (0 : ℝ)..(1 / lam),
          s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) -
        (((⌈α⌉ : ℝ) - α) - q * S_sin * lam)) =o[𝓝[>] (0 : ℝ)] id := by
    have ho_raw := isLittleO_integral_evenFloorScaled hα hnotint heven hk0
    rw [integral_rpow_sub_one_div_evenFloorDenom hα hnotint heven,
      integral_rpow_div_evenFloorDenom hα hnotint heven] at ho_raw
    simp_rw [← evenFloorDenom_def] at ho_raw
    refine (ho_raw.const_mul_left (α * Real.sin (α * Real.pi) / Real.pi)).congr'
      (Eventually.of_forall fun lam ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hsin_d_ne : Real.sin (((α + 1) / α) * Real.pi) ≠ 0 := by
      have hsub : ((α + 1) / α) * Real.pi - Real.pi = Real.pi / α := by
        field_simp [hα0.ne']; ring
      have hsin_pos' : 0 < Real.sin (Real.pi / α) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hα0)
          (div_lt_self Real.pi_pos (by linarith : 1 < α))
      have hsin_eq : Real.sin (((α + 1) / α) * Real.pi - Real.pi) =
          -Real.sin (((α + 1) / α) * Real.pi) := Real.sin_sub_pi _
      rw [hsub] at hsin_eq
      linarith
    have hid1 : (α * Real.sin (α * Real.pi) / Real.pi) *
        (Real.pi * ((⌈α⌉ : ℝ) - α) / (α * Real.sin (α * Real.pi))) = (⌈α⌉ : ℝ) - α := by
      field_simp [hα0.ne', hsin_pos.ne', Real.pi_ne_zero]
    have hid2 : (α * Real.sin (α * Real.pi) / Real.pi) *
        (q * lam * (Real.pi * Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) /
          (α * Real.sin (α * Real.pi) * Real.sin (((α + 1) / α) * Real.pi)))) =
        q * S_sin * lam := by
      dsimp only [S_sin]
      field_simp [hα0.ne', hsin_pos.ne', Real.pi_ne_zero, hsin_d_ne]
    dsimp only [q]
    rw [mul_sub, mul_sub, hid1, hid2]
  have ho_all : (fun lam : ℝ ↦ evenFloorLhs α k lam - L * lam) =o[𝓝[>] (0 : ℝ)] id := by
    refine ((ho_cos.add ho_pow).sub ho_int).congr' (Eventually.of_forall fun lam ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [evenFloorLhs_def, natFloor_div_two_of_bounds hlo hhi]
    dsimp only [c, q, L]
    linarith [hceil_eq]
  have hbound_ev := ho_all.def (half_pos (neg_pos.mpr hL_neg))
  filter_upwards [hbound_ev, self_mem_nhdsWithin] with lam hlam_o hlam_pos
  have hlam_gt : (0 : ℝ) < lam := hlam_pos
  rw [Real.norm_eq_abs, abs_sub_le_iff, id_eq, Real.norm_of_nonneg hlam_gt.le] at hlam_o
  nlinarith

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even,
$\lambda \in (0, 1/2)$, and $k \ge 1$, `evenFloorLhs α k lam < 0`. -/
theorem evenFloorLhs_lt_zero {α lam : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hlam0 : 0 < lam)
    (hlam_half : lam < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    evenFloorLhs α k lam < 0 := by
  obtain ⟨lam₀, hlt0, hmem0⟩ :=
    ((eventually_evenFloorLhs_lt_zero hα hnotint heven hk).and (Ioo_mem_nhdsGT hlam0)).exists
  have hanti := antitoneOn_evenFloorLhs hα hnotint heven hk
    ⟨hmem0.1, hmem0.2.trans hlam_half⟩ ⟨hlam0, hlam_half⟩ hmem0.2.le
  exact hanti.trans_lt hlt0

/-! ### Final Section 6 Hara--Hino remainder bound (`\eqref{eq:F lower}` and `\eqref{eq:goal2}`) -/

/-- Scaled lower bound on the Hara--Hino remainder integral for $\alpha > 2$ with
$\alpha \notin \mathbb{N}$, $\lfloor \alpha \rfloor_+$ even, $\lambda \in (0, 1]$, and
$k \in \mathbb{N}$:
$\lambda^{-\alpha} \int_0^{1/\lambda} \frac{s^{\alpha - 1}(1 - \lambda s)^{\alpha k}}{D_\alpha(s)}
\,ds \le \int_0^1 F(t, \lambda, k)\,dt$. -/
theorem integral_haraHinoKernel_ge_evenFloor {α lam : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (k : ℕ) :
    lam ^ (-α) * ∫ s in (0 : ℝ)..(1 / lam),
      s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s ≤
      ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k := by
  have hα0 : 0 < α := by linarith
  have hsin := sin_mul_pi_pos_of_even_natFloor hα0 hnotint heven
  let g₁ : ℝ → ℝ := fun t ↦
    t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) /
      (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α))
  let g₂ : ℝ → ℝ := fun t ↦
    t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
      (lam ^ (α * (k : ℝ)) /
        ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1))
  have hd1_pos : ∀ t : ℝ, 0 ≤ t →
      0 < t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) :=
    fun t ht ↦ by
      have hid : t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) =
          (t ^ α - lam ^ α * Real.cos (α * Real.pi)) ^ 2 +
            lam ^ (2 * α) * Real.sin (α * Real.pi) ^ 2 := by
        rw [mul_comm 2 α, Real.rpow_mul ht, Real.rpow_two, Real.rpow_mul hlam0.le, Real.rpow_two]
        linear_combination -(lam ^ α) ^ 2 * Real.sin_sq_add_cos_sq (α * Real.pi)
      rw [hid]
      have hlam2α : 0 < lam ^ (2 * α) := Real.rpow_pos_of_pos hlam0 (2 * α)
      positivity
  have hd2_pos : ∀ t : ℝ, 0 ≤ t →
      0 < (lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1 := fun t ht ↦ by
    simpa only [evenFloorDenom_def] using
      evenFloorDenom_pos hα0 hnotint heven (mul_nonneg hlam0.le ht)
  have hg₁_int : IntervalIntegrable g₁ volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (α * (k : ℝ)) /
        (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.div
        ((continuousOn_const.sub continuousOn_id).rpow_const (fun t ht ↦ Or.inr (by positivity)))
        (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).sub
          (((continuousOn_const.mul
            (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le)).mul continuousOn_const).mul
              continuousOn_const)).add continuousOn_const)
        (fun t ht ↦ (hd1_pos t ht.1).ne')
    have hmul :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).mul_continuousOn hcont
    refine hmul.congr fun t _ ↦ ?_
    dsimp only [g₁]; ring
  have hg₂_int : IntervalIntegrable g₂ volume 0 1 := by
    have hfull := intervalIntegrable_haraHinoKernel hα0 hnotint hlam0 hlam1 k
    have hsub := hfull.sub hg₁_int
    refine hsub.congr fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [haraHinoKernel_eq_real ht.1.le hlam0.le]
    dsimp only [g₁, g₂]; ring
  have hcomp : lam * ∫ s in (0 : ℝ)..(1 / lam), g₁ (lam * s) = ∫ t in (0 : ℝ)..1, g₁ t := by
    have h := intervalIntegral.smul_integral_comp_mul_left (f := g₁) (a := 0) (b := 1 / lam) lam
    simpa only [smul_eq_mul, mul_zero, mul_one_div_cancel hlam0.ne'] using h
  have hscale_eq :
      lam ^ (-α) * ∫ s in (0 : ℝ)..(1 / lam),
        s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s =
      ∫ t in (0 : ℝ)..1, g₁ t := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 1 / lam)] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · dsimp only [g₁]
      simp [Real.zero_rpow (by linarith : α - 1 ≠ 0)]
    · dsimp only [g₁]
      have h1 : (lam * s) ^ (α - 1) = lam ^ (α - 1) * s ^ (α - 1) :=
        Real.mul_rpow hlam0.le hs_pos.le
      have h2 : (lam * s) ^ α = lam ^ α * s ^ α := Real.mul_rpow hlam0.le hs_pos.le
      have h3 : (lam * s) ^ (2 * α) = lam ^ (2 * α) * s ^ (2 * α) :=
        Real.mul_rpow hlam0.le hs_pos.le
      have hden_scale :
          (lam * s) ^ (2 * α) - 2 * (lam * s) ^ α * lam ^ α * Real.cos (α * Real.pi) +
            lam ^ (2 * α) =
          lam ^ (2 * α) * evenFloorDenom α s := by
        rw [h2, h3, evenFloorDenom_def]
        have hlam_sq : lam ^ α * lam ^ α = lam ^ (2 * α) := by
          rw [← Real.rpow_add hlam0, two_mul]
        calc lam ^ (2 * α) * s ^ (2 * α) -
              2 * (lam ^ α * s ^ α) * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)
            = lam ^ (2 * α) * s ^ (2 * α) -
                2 * (lam ^ α * lam ^ α) * s ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α) := by ring
          _ = lam ^ (2 * α) * (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1) := by
                rw [hlam_sq]; ring
      have hden_ne : evenFloorDenom α s ≠ 0 := (evenFloorDenom_pos hα0 hnotint heven hs_pos.le).ne'
      have hlam2α_ne : lam ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hlam0 (2 * α)).ne'
      have hlam_pow : lam * lam ^ (α - 1) / lam ^ (2 * α) = lam ^ (-α) := by
        have hnum : lam * lam ^ (α - 1) = lam ^ α := by
          rw [← Real.rpow_one_add' hlam0.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel]
        rw [hnum, ← Real.rpow_sub hlam0]
        congr 1; ring
      rw [h1, hden_scale]
      calc lam ^ (-α) * (s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s)
          = (lam * lam ^ (α - 1) / lam ^ (2 * α)) *
              (s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s) := by
            rw [hlam_pow]
        _ = lam * (lam ^ (α - 1) * s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) /
              (lam ^ (2 * α) * evenFloorDenom α s)) := by
            field_simp [hlam2α_ne, hden_ne]
  rw [hscale_eq]
  refine intervalIntegral.integral_mono_on zero_le_one hg₁_int
    (intervalIntegrable_haraHinoKernel hα0 hnotint hlam0 hlam1 k) fun t ht ↦ ?_
  rw [haraHinoKernel_eq_real ht.1 hlam0.le]
  have hg₂_nn : 0 ≤ g₂ t := by
    dsimp only [g₂]
    have hd2 := hd2_pos t ht.1
    have h1 : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.1 _
    have h2 : 0 ≤ (1 - t) ^ (α * (k : ℝ)) := Real.rpow_nonneg (by linarith [ht.2]) _
    have h3 : 0 ≤ lam ^ (α * (k : ℝ)) := Real.rpow_nonneg hlam0.le _
    positivity
  have heq : t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
      (1 / (t ^ (2 * α) - 2 * t ^ α * lam ^ α * Real.cos (α * Real.pi) + lam ^ (2 * α)) +
        lam ^ (α * (k : ℝ)) /
          ((lam * t) ^ (2 * α) - 2 * (lam * t) ^ α * Real.cos (α * Real.pi) + 1)) =
      g₁ t + g₂ t := by
    dsimp only [g₁, g₂]; ring
  linarith

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even,
$\lambda \in (0, 1]$, and $k \ge 1$,
$\mathrm{Re} \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k} -
\frac{\alpha \lambda^\alpha \sin(\alpha\pi)}{\pi} \int_0^1 F(t, \lambda, k)\,dt <
\alpha (1 + \lambda)^{\alpha k}$. -/
theorem evenFloor_haraHino_rhs_lt {α lam : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ ω ∈ rootsOfUnitySet α, ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re -
      α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
        ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k <
      α * (1 + lam) ^ (α * (k : ℝ)) := by
  have hα0 : 0 < α := by linarith
  have hsin := sin_mul_pi_pos_of_even_natFloor hα0 hnotint heven
  have hC_pos : 0 < α * lam ^ α * Real.sin (α * Real.pi) / Real.pi := by positivity
  by_cases hlam_half : lam < 1 / 2
  · have hsum_le := norm_sum_rootsOfUnitySet_le_evenFloor hα hnotint heven hlam0 hlam1 k
    have hint_ge := integral_haraHinoKernel_ge_evenFloor hα hnotint heven hlam0 hlam1 k
    have hlhs_lt := evenFloorLhs_lt_zero hα hnotint heven hlam0 hlam_half hk
    rw [evenFloorLhs_def] at hlhs_lt
    have hmul_int :
        (α * Real.sin (α * Real.pi) / Real.pi) *
          (∫ s in (0 : ℝ)..(1 / lam),
            s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s) ≤
        α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k := by
      have hlam_cancel : α * lam ^ α * Real.sin (α * Real.pi) / Real.pi * lam ^ (-α) =
          α * Real.sin (α * Real.pi) / Real.pi := by
        have h1 : lam ^ α * lam ^ (-α) = 1 := by
          rw [← Real.rpow_add hlam0, add_neg_cancel, Real.rpow_zero]
        calc α * lam ^ α * Real.sin (α * Real.pi) / Real.pi * lam ^ (-α)
            = (α * Real.sin (α * Real.pi) / Real.pi) * (lam ^ α * lam ^ (-α)) := by ring
          _ = α * Real.sin (α * Real.pi) / Real.pi := by rw [h1, mul_one]
      calc (α * Real.sin (α * Real.pi) / Real.pi) *
            (∫ s in (0 : ℝ)..(1 / lam),
              s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s)
          = (α * lam ^ α * Real.sin (α * Real.pi) / Real.pi) *
              (lam ^ (-α) * ∫ s in (0 : ℝ)..(1 / lam),
                s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) / evenFloorDenom α s) := by
            rw [← mul_assoc, hlam_cancel]
        _ ≤ α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
              ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k :=
            mul_le_mul_of_nonneg_left hint_ge hC_pos.le
    linarith
  · have hsum_le :=
      sum_rootsOfUnitySet_le_of_half_le hα hnotint heven (not_lt.mp hlam_half) hlam1 hk
    have hint_pos : 0 < ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_haraHinoKernel hα0 hnotint hlam0 hlam1 k)
        (fun t ht ↦ haraHinoKernel_pos hα0 hnotint ht.1 ht.2 hlam0 k) zero_lt_one
    have hprod_pos : 0 < α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
        ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k :=
      mul_pos hC_pos hint_pos
    linarith

end Papers.arxiv_2111_02747
