module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.StrictConvexity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Counterexample to Convexity of Low-Level QPSK Mutual Information on $[0, 3/2]$

In Section I (`convex-09.tex`, line 122, Fig. 2), the source paper
asserts that $\mathcal{I}^L(\gamma)$ is convex on $\gamma \in [0, 1.5]$. This module disproves
that claim under standard Lean axioms by proving $(\mathcal{I}^L)''(36/25) < 0$ via explicit
Gaussian-tail and interval-integral quadrature bounds on the $\mathrm{sech}^4$ representation from
`Papers.arxiv_2105_11272.StrictConvexity`, and deducing that $\mathcal{I}^L$ is not convex on
$[0, 3/2]$.

## Main declarations

- `Papers.arxiv_2105_11272.deriv_deriv_qpskLowMutualInfo_neg_at`: strict negativity
  $(\mathcal{I}^L)''(36 / 25) < 0$ at $\gamma = 36 / 25 \in (0, 3 / 2)$.
- `Papers.arxiv_2105_11272.not_convexOn_qpskLowMutualInfo_Icc_three_halves`: disproof of
  `ConvexOn ℝ (Set.Icc (0 : ℝ) (3 / 2)) qpskLowMutualInfo`.

## Source correspondence

Refutes the Section I (`convex-09.tex`, line 122, Fig. 2) claim that $\mathcal{I}^L(\gamma)$ is
convex on $\gamma \in [0, 1.5]$: `deriv_deriv_qpskLowMutualInfo_neg_at`,
`not_convexOn_qpskLowMutualInfo_Icc_three_halves`.

## Formalization notes

In Section I (`convex-09.tex`, line 122, Fig. 2), the source paper asserts convexity of
$\mathcal{I}^L(\gamma)$ on $\gamma \in [0, 1.5]$. In fact, $\mathcal{I}^L$ is strictly concave at
$\gamma = 36 / 25 = 1.44 \in (0, 3/2)$ (`deriv_deriv_qpskLowMutualInfo_neg_at`), refuting
convexity on $[0, 3/2]$ (`not_convexOn_qpskLowMutualInfo_Icc_three_halves`).
-/

public section

namespace Papers.arxiv_2105_11272

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

/-! ### Computable Natural-Number Quadrature Certificates -/

section ComputableCertificates

private def expLBNum (p q : ℕ) : ℕ :=
  24 * q ^ 4 + 24 * p * q ^ 3 + 12 * p ^ 2 * q ^ 2 + 4 * p ^ 3 * q + p ^ 4
private def expLBDen (q : ℕ) : ℕ := 24 * q ^ 4
private def coshLBNum (p q : ℕ) : ℕ := 24 * q ^ 4 + 12 * p ^ 2 * q ^ 2 + p ^ 4
private def coshLBDen (q : ℕ) : ℕ := 24 * q ^ 4
private def expUBUnitNum (p q : ℕ) : ℕ :=
  96 * q ^ 4 + 96 * p * q ^ 3 + 48 * p ^ 2 * q ^ 2 + 16 * p ^ 3 * q + 5 * p ^ 4
private def expUBUnitDen (q : ℕ) : ℕ := 96 * q ^ 4
private def coshHalfUBNum (p q : ℕ) : ℕ := 96 * q ^ 4 + 48 * p ^ 2 * q ^ 2 + 5 * p ^ 4
private def coshHalfUBDen (q : ℕ) : ℕ := 96 * q ^ 4

private def zMinNat (aNum bNum : ℤ) : ℕ := if bNum ≤ 0 then bNum.natAbs else aNum.natAbs
private def uMinNat (aNum bNum : ℤ) (d : ℕ) : ℕ :=
  if 60 * bNum + 72 * (d : ℤ) < 0 then (60 * bNum + 72 * (d : ℤ)).natAbs
  else if 0 < 60 * aNum + 72 * (d : ℤ) then (60 * aNum + 72 * (d : ℤ)).natAbs else 0
private def lhsNumNat (aNum bNum : ℤ) (d : ℕ) : ℕ :=
  (bNum - aNum).natAbs * expLBDen (d ^ 2) * coshLBDen (25 * d) ^ 4
private def lhsDenNat (aNum bNum : ℤ) (d : ℕ) : ℕ :=
  d * expLBNum (zMinNat aNum bNum ^ 2) (d ^ 2) * coshLBNum (uMinNat aNum bNum d) (25 * d) ^ 4
private def lhsCeilNat (aNum bNum : ℤ) (d : ℕ) : ℕ :=
  (100000 * lhsNumNat aNum bNum d + lhsDenNat aNum bNum d - 1) / lhsDenNat aNum bNum d

private def uMaxNat (aMag bMag d : ℕ) : ℕ :=
  let u1 := if 4245 * aMag ≤ 3600 * d then 3600 * d - 4245 * aMag else 4245 * aMag - 3600 * d
  let u2 := if 4242 * bMag ≤ 3600 * d then 3600 * d - 4242 * bMag else 4242 * bMag - 3600 * d
  if u1 ≤ u2 then u2 else u1
private def rhsNumNat (aMag bMag d : ℕ) : ℕ :=
  (aMag - bMag) * expUBUnitDen (2 * d ^ 2) ^ 2 * (coshHalfUBDen (5000 * d) ^ 2) ^ 4
private def rhsDenNat (aMag bMag d : ℕ) : ℕ :=
  d * expUBUnitNum (aMag ^ 2) (2 * d ^ 2) ^ 2 *
    (2 * coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) ^ 2 - coshHalfUBDen (5000 * d) ^ 2) ^ 4
private def rhsFloorNat (aMag bMag d : ℕ) : ℕ :=
  (100000 * rhsNumNat aMag bMag d) / rhsDenNat aMag bMag d

private def natSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => natSum n f + f n
private lemma natSum_eq_finset (n : ℕ) (f : ℕ → ℕ) :
    natSum n f = ∑ k ∈ Finset.range n, f k := by
  induction n with | zero => rfl | succ k ih => rw [natSum, Finset.sum_range_succ, ih]

private lemma lhs_cert_ineq :
    natSum 36 (fun k ↦ lhsCeilNat (-87 + 2 * k) (-85 + 2 * k) 60) + lhsCeilNat (-10) (-8) 5 +
      lhsCeilNat (-32) (-29) 20 + lhsCeilNat (-1) 0 4 + lhsCeilNat 0 1 2 ≤ 17078 := by
  decide
private lemma rhs_cert_ineq :
    35304 ≤ natSum 36 (fun k ↦ rhsFloorNat (112 - 3 * k) (109 - 3 * k) 80) := by decide
private lemma rhs_grid_ok : ∀ k ∈ Finset.range 36,
    (112 - 3 * k) ^ 2 ≤ 2 * 80 ^ 2 ∧ uMaxNat (112 - 3 * k) (109 - 3 * k) 80 ≤ 5000 * 80 := by
  decide

end ComputableCertificates

noncomputable section

/-! ### Elementary Exponential and Hyperbolic Bounds -/

section ElementaryBounds

private def expLB (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
private def coshLB (t : ℝ) : ℝ := 1 + t ^ 2 / 2 + t ^ 4 / 24
private def expUBUnit (u : ℝ) : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + (5 / 96) * u ^ 4
private def coshHalfUB (u : ℝ) : ℝ := 1 + u ^ 2 / 2 + (5 / 96) * u ^ 4
private def coshUB (t : ℝ) : ℝ := 2 * coshHalfUB (t / 2) ^ 2 - 1

private lemma expLB_pos {x : ℝ} (hx : 0 ≤ x) : 0 < expLB x := by dsimp [expLB]; positivity
private lemma coshLB_pos (t : ℝ) : 0 < coshLB t := by dsimp [coshLB]; positivity

private lemma exp_neg_le_inv_expLB {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (expLB x)⁻¹ := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_succ, Nat.reduceMul] at h
  have hle : expLB x ≤ Real.exp x := by dsimp [expLB]; linarith
  rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (expLB_pos hx) hle

private lemma coshLB_le_cosh (t : ℝ) : coshLB t ≤ Real.cosh t := by
  suffices h : ∀ u : ℝ, 0 ≤ u → coshLB u ≤ Real.cosh u by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · simpa [coshLB, neg_sq, Real.cosh_neg, show (-t) ^ 4 = t ^ 4 by ring] using
        h (-t) (neg_nonneg.mpr ht)
  intro u hu
  let f₁ : ℝ → ℝ := fun x ↦ Real.sinh x - x
  have hf₁ : MonotoneOn f₁ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [f₁]; fun_prop)
      (fun x _ ↦ ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).hasDerivWithinAt)
      (fun x _ ↦ sub_nonneg.mpr (Real.one_le_cosh x))
  let f₂ : ℝ → ℝ := fun x ↦ Real.cosh x - (1 + x ^ 2 / 2)
  have hf₂ : MonotoneOn f₂ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [f₂]; fun_prop)
      (f' := f₁) (fun x _ ↦ ((Real.hasDerivAt_cosh x).sub ((hasDerivAt_const x 1).add
        ((hasDerivAt_pow 2 x).div_const 2))).hasDerivWithinAt.congr_deriv (by dsimp [f₁]; simp))
      (fun x hx ↦ by
        have h0 := hf₁ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (interior_subset hx) (interior_subset hx)
        dsimp [f₁] at h0 ⊢; linarith [Real.sinh_zero])
  let f₃ : ℝ → ℝ := fun x ↦ Real.sinh x - (x + x ^ 3 / 6)
  have hf₃ : MonotoneOn f₃ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [f₃]; fun_prop)
      (f' := f₂) (fun x _ ↦ ((Real.hasDerivAt_sinh x).sub ((hasDerivAt_id x).add
        ((hasDerivAt_pow 3 x).div_const 6))).hasDerivWithinAt.congr_deriv (by dsimp [f₂]; ring))
      (fun x hx ↦ by
        have h0 := hf₂ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (interior_subset hx) (interior_subset hx)
        dsimp [f₂] at h0 ⊢; norm_num at h0; linarith)
  let f₄ : ℝ → ℝ := fun x ↦ Real.cosh x - coshLB x
  have hf₄ : MonotoneOn f₄ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [f₄, coshLB]; fun_prop)
      (f' := f₃) (fun x _ ↦ ((Real.hasDerivAt_cosh x).sub (((hasDerivAt_const x 1).add
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)))
        |>.hasDerivWithinAt.congr_deriv (by dsimp [f₃]; ring))
      (fun x hx ↦ by
        have h0 := hf₃ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (interior_subset hx) (interior_subset hx)
        dsimp [f₃] at h0 ⊢; norm_num at h0; linarith)
  have hle := hf₄ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp [f₄, coshLB] at hle ⊢; norm_num at hle; linarith

private lemma coshLB_mono_of_abs {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ |t|) :
    coshLB s ≤ coshLB t := by
  have hsq : s ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact sq_le_sq' (by linarith) hst
  have h4 : s ^ 4 ≤ t ^ 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact sq_le_sq' (by nlinarith [sq_nonneg s, sq_nonneg t]) hsq
  dsimp [coshLB]; linarith

private lemma inv_expPosUB_le_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    (expUBUnit (x / 2) ^ 2)⁻¹ ≤ Real.exp (-x) := by
  have h := Real.exp_bound (abs_le.mpr ⟨by linarith, by linarith⟩ : |x / 2| ≤ 1)
    (by norm_num : (0 : ℕ) < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_succ, Nat.reduceMul, abs_of_nonneg (by linarith : 0 ≤ x / 2)] at h
  have hsub : Real.exp (x / 2) ≤ expUBUnit (x / 2) := by
    have h2 := (abs_le.mp h).2; dsimp [expUBUnit]; linarith
  have hexp : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos x)
    (hexp ▸ pow_le_pow_left₀ (Real.exp_pos _).le hsub 2)

private lemma coshUB_pos (t : ℝ) : 0 < coshUB t := by
  have h1 : 1 ≤ coshHalfUB (t / 2) := by
    dsimp [coshHalfUB]; linarith [show 0 ≤ (t / 2) ^ 2 / 2 by positivity,
      show 0 ≤ (5 / 96 : ℝ) * (t / 2) ^ 4 by positivity]
  dsimp [coshUB]; nlinarith

private lemma cosh_le_coshUB {t : ℝ} (ht : |t| ≤ 2) : Real.cosh t ≤ coshUB t := by
  have hhalf : |t / 2| ≤ 1 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have h1 := Real.exp_bound hhalf (by norm_num : (0 : ℕ) < 4)
  have h2 := Real.exp_bound (by simpa [abs_neg] using hhalf : |-(t / 2)| ≤ 1)
    (by norm_num : (0 : ℕ) < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_succ, Nat.reduceMul, abs_neg] at h1 h2
  have hb1 := (abs_le.mp h1).2; have hb2 := (abs_le.mp h2).2
  have hpow4 : |t / 2| ^ 4 = (t / 2) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  rw [hpow4] at hb1 hb2
  have hch : Real.cosh (t / 2) ≤ coshHalfUB (t / 2) := by
    rw [Real.cosh_eq]; dsimp [coshHalfUB]
    linarith [show (-(t / 2)) ^ 2 = (t / 2) ^ 2 by ring,
      show (-(t / 2)) ^ 3 = -(t / 2) ^ 3 by ring]
  have hdup : Real.cosh t = 2 * Real.cosh (t / 2) ^ 2 - 1 := by
    have ha := Real.cosh_two_mul (t / 2); have hb := Real.cosh_sq_sub_sinh_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at ha; linarith
  rw [hdup]; dsimp [coshUB]; linarith [pow_le_pow_left₀ (Real.cosh_pos _).le hch 2]

private lemma coshUB_mono_of_abs {s t : ℝ} (hs : 0 ≤ s) (hst : |t| ≤ s) :
    coshUB t ≤ coshUB s := by
  have hsq : (t / 2) ^ 2 ≤ (s / 2) ^ 2 := by
    rw [← sq_abs (t / 2), abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact sq_le_sq' (by linarith [abs_nonneg t]) (by linarith)
  have h4 : (t / 2) ^ 4 ≤ (s / 2) ^ 4 := by
    rw [show (t / 2) ^ 4 = ((t / 2) ^ 2) ^ 2 by ring,
      show (s / 2) ^ 4 = ((s / 2) ^ 2) ^ 2 by ring]
    exact sq_le_sq' (by nlinarith [sq_nonneg (t / 2), sq_nonneg (s / 2)]) hsq
  have hc : coshHalfUB (t / 2) ≤ coshHalfUB (s / 2) := by dsimp [coshHalfUB]; linarith
  have hsq2 : coshHalfUB (t / 2) ^ 2 ≤ coshHalfUB (s / 2) ^ 2 :=
    pow_le_pow_left₀ (by dsimp [coshHalfUB]; positivity) hc 2
  dsimp [coshUB]; linarith

end ElementaryBounds

/-! ### Gaussian Reduction, Tail Bounds, and Interval Quadrature -/

section Quadrature

private lemma integrable_exp_neg_sq_mul_inv_cosh_pow_four (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2) * (Real.cosh (a * z + b))⁻¹ ^ 4) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hgauss := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) hv).mp (integrable_inv_cosh_pow_gaussianReal a b 4)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have heq : (fun z : ℝ ↦ Real.sqrt Real.pi *
      (gaussianPDFReal 0 (1 / 2 : ℝ≥0) z • (Real.cosh (a * z + b))⁻¹ ^ 4)) =
      fun z : ℝ ↦ Real.exp (-z ^ 2) * (Real.cosh (a * z + b))⁻¹ ^ 4 := by
    ext z; dsimp [smul_eq_mul]; rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show -(z ^ 2) / (2 * (1 / 2 : ℝ)) = -z ^ 2 by ring]
    field_simp [hpi.ne']
  rw [← heq]; exact hgauss.const_mul (Real.sqrt Real.pi)

private lemma integral_inv_cosh_pow_four_eq_inv_sqrt_pi_mul (a b : ℝ) :
    ∫ z : ℝ, (Real.cosh (a * z + b))⁻¹ ^ 4 ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ z : ℝ, Real.exp (-z ^ 2) * (Real.cosh (a * z + b))⁻¹ ^ 4 := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv]
  have heq : (fun z : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) z • (Real.cosh (a * z + b))⁻¹ ^ 4) =
      fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ *
        (Real.exp (-z ^ 2) * (Real.cosh (a * z + b))⁻¹ ^ 4) := by
    ext z; dsimp [smul_eq_mul]; rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show -(z ^ 2) / (2 * (1 / 2 : ℝ)) = -z ^ 2 by ring, mul_assoc]
  rw [heq, integral_const_mul]

private lemma tail_Ioi_le {a b c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hsech : ∀ z : ℝ, c < z → C ≤ |a * z + b|) :
    ∫ z in Set.Ioi c, Real.exp (-z ^ 2) * (Real.cosh (a * z + b))⁻¹ ^ 4 ≤
      c⁻¹ * (expLB (c ^ 2))⁻¹ * (coshLB C)⁻¹ ^ 4 := by
  have hint_e : IntegrableOn (fun z : ℝ ↦ Real.exp (-c * z)) (Set.Ioi c) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) c
  have hmono : ∫ z in Set.Ioi c, Real.exp (-z ^ 2) * (Real.cosh (a * z + b))⁻¹ ^ 4 ≤
      ∫ z in Set.Ioi c, Real.exp (-c * z) * (coshLB C)⁻¹ ^ 4 := by
    refine setIntegral_mono_on (integrable_exp_neg_sq_mul_inv_cosh_pow_four _ _).integrableOn
      (hint_e.mul_const _) measurableSet_Ioi fun z hz ↦ ?_
    have hz_gt : c < z := hz
    have h1 : Real.exp (-z ^ 2) ≤ Real.exp (-c * z) := Real.exp_le_exp.mpr (by nlinarith)
    have hch : coshLB C ≤ Real.cosh (a * z + b) :=
      (coshLB_mono_of_abs hC (hsech z hz_gt)).trans (coshLB_le_cosh _)
    exact mul_le_mul h1 (pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_anti₀ (coshLB_pos _) hch) 4) (by positivity) (Real.exp_pos _).le
  have hderiv : ∀ z ∈ Set.Ici c,
      HasDerivAt (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) (Real.exp (-c * z)) z := fun z _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) z := by
      simpa using (hasDerivAt_id z).const_mul (-c)
    refine ((hd.exp.const_mul c⁻¹).neg).congr_deriv ?_; field_simp [hc.ne']
  have htend : Tendsto (fun t : ℝ ↦ -(c⁻¹ * Real.exp (-c * t))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(c⁻¹ * 0) by ring]
    exact (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds_iff.mpr rfl).neg_mul_atTop (by linarith) tendsto_id))).neg
  have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun z _ ↦ (Real.exp_pos _).le) htend
  rw [integral_mul_const, heval] at hmono
  have hexp_le : Real.exp (-c ^ 2) ≤ (expLB (c ^ 2))⁻¹ := exp_neg_le_inv_expLB (sq_nonneg c)
  have hev : (0 - -(c⁻¹ * Real.exp (-c * c))) * (coshLB C)⁻¹ ^ 4 =
      c⁻¹ * Real.exp (-c ^ 2) * (coshLB C)⁻¹ ^ 4 := by
    rw [show -c * c = -c ^ 2 by ring]; ring
  rw [hev] at hmono
  exact hmono.trans (by gcongr)

private lemma lhs_tails_le :
    (∫ z in Set.Iic (-2 : ℝ),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in Set.Ioi (1 / 2 : ℝ),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) ≤ 12 / 100000 := by
  have hR := tail_Ioi_le (a := 12 / 5) (b := 72 / 25) (c := 1 / 2) (C := 102 / 25)
    (by norm_num) (by norm_num) fun z hz ↦ (by linarith : (102 / 25 : ℝ) ≤ _).trans (le_abs_self _)
  let f : ℝ → ℝ := fun z ↦
    Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4
  have href : ∫ z in Set.Iic (-2 : ℝ), f z =
      ∫ z in Set.Ioi (2 : ℝ), Real.exp (-z ^ 2) * (Real.cosh (-(12 / 5 : ℝ) * z +
        72 / 25))⁻¹ ^ 4 := by
    have h1 := (integral_indicator (μ := volume) (s := Set.Iic (-2 : ℝ))
      measurableSet_Iic (f := f)).symm
    have h2 := (integral_neg_eq_self (Set.indicator (Set.Iic (-2 : ℝ)) f) volume).symm
    have h3 : (fun z : ℝ ↦ Set.indicator (Set.Iic (-2 : ℝ)) f (-z)) =
        Set.indicator (Set.Ici (2 : ℝ)) (fun z ↦ f (-z)) := by
      ext z; simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici]
      split_ifs <;> first | rfl | linarith
    rw [h1, h2, h3, integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    dsimp [f]; rw [neg_sq, show (12 / 5 : ℝ) * -z + 72 / 25 = -(12 / 5 : ℝ) * z + 72 / 25 by ring]
  have hL := href ▸ tail_Ioi_le (a := -(12 / 5 : ℝ)) (b := 72 / 25) (c := 2) (C := 48 / 25)
    two_pos (by norm_num) fun z hz ↦ (by linarith : (48 / 25 : ℝ) ≤
      -(-(12 / 5 : ℝ) * z + 72 / 25)).trans
      (neg_le_abs _)
  have hL_num : (2 : ℝ)⁻¹ * (expLB (2 ^ 2))⁻¹ * (coshLB (48 / 25))⁻¹ ^ 4 ≤ 11 / 100000 := by
    dsimp [expLB, coshLB]; norm_num
  have hR_num : (1 / 2 : ℝ)⁻¹ * (expLB ((1 / 2) ^ 2))⁻¹ * (coshLB (102 / 25))⁻¹ ^ 4 ≤
      1 / 100000 := by
    dsimp [expLB, coshLB]; norm_num
  linarith

private lemma lhs_split_integral :
    ∫ z : ℝ, Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4 =
      (∫ z in Set.Iic (-2 : ℝ),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in (-2 : ℝ)..(-8 / 5),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in (-8 / 5 : ℝ)..(-29 / 20),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in (-29 / 20 : ℝ)..(-1 / 4),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in (-1 / 4 : ℝ)..0,
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in (0 : ℝ)..(1 / 2),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) +
      (∫ z in Set.Ioi (1 / 2 : ℝ),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) := by
  have hf := integrable_exp_neg_sq_mul_inv_cosh_pow_four (12 / 5 : ℝ) (72 / 25 : ℝ)
  have hsub := intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn
    (a := (-2 : ℝ)) (b := (1 / 2 : ℝ))
  have hadd := intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn
    (b := (1 / 2 : ℝ))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := -2) (b := -8 / 5))
    (hf.intervalIntegrable (a := -8 / 5) (b := -29 / 20))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := -2) (b := -29 / 20))
    (hf.intervalIntegrable (a := -29 / 20) (b := -1 / 4))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := -2) (b := -1 / 4)) (hf.intervalIntegrable (a := -1 / 4) (b := 0))
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := -2) (b := 0)) (hf.intervalIntegrable (a := 0) (b := 1 / 2))
  linarith

private lemma lhs_intervalIntegral_le {aNum bNum : ℤ} {d : ℕ} (hd : 0 < d) (hab : aNum ≤ bNum)
    (hsgn : bNum ≤ 0 ∨ 0 ≤ aNum) :
    ∫ z in ((aNum : ℝ) / d)..((bNum : ℝ) / d),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4 ≤
      (lhsCeilNat aNum bNum d : ℝ) / 100000 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have habR : (aNum : ℝ) / d ≤ (bNum : ℝ) / d :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hdR.le
  set zMin : ℝ := (zMinNat aNum bNum : ℝ) / d
  set uMin : ℝ := (uMinNat aNum bNum d : ℝ) / (25 * d)
  have hpoint : ∀ z ∈ Set.Icc ((aNum : ℝ) / d) ((bNum : ℝ) / d),
      Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4 ≤
        (expLB (zMin ^ 2))⁻¹ * (coshLB uMin)⁻¹ ^ 4 := by
    intro z hz
    have hnatAbs : ∀ k : ℤ, (k.natAbs : ℝ) = |(k : ℝ)| := fun k ↦ by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hz_min_sq : zMin ^ 2 ≤ z ^ 2 := by
      dsimp [zMin, zMinNat]; rw [div_pow]
      rcases hsgn with hb | ha
      · have hbR : (bNum : ℝ) ≤ 0 := by exact_mod_cast hb
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hb)), hnatAbs,
          abs_of_nonpos hbR, show z ^ 2 = (-z) ^ 2 by ring, ← div_pow]
        exact pow_le_pow_left₀ (div_nonneg (neg_nonneg.mpr hbR) hdR.le)
          (by rw [neg_div]; linarith [hz.2]) 2
      · split_ifs with hb
        · have hb0 : bNum = 0 := le_antisymm hb (hab.trans' ha)
          subst hb0; simp [sq_nonneg]
        · have haR : (0 : ℝ) ≤ aNum := by exact_mod_cast ha
          rw [hnatAbs, abs_of_nonneg haR, ← div_pow]
          exact pow_le_pow_left₀ (div_nonneg haR hdR.le) hz.1 2
    have hexp_le := (Real.exp_le_exp.mpr (neg_le_neg hz_min_sq)).trans
      (exp_neg_le_inv_expLB (sq_nonneg zMin))
    have hu_le : uMin ≤ |(12 / 5 : ℝ) * z + 72 / 25| := by
      dsimp [uMin, uMinNat]; split_ifs with h1 h2
      · have h1R : ((60 * bNum + 72 * (d : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1.le
        rw [hnatAbs, abs_of_nonpos h1R]; push_cast
        have ht : -(60 * (bNum : ℝ) + 72 * d) / (25 * d) =
            -((12 / 5 : ℝ) * ((bNum : ℝ) / d) + 72 / 25) := by field_simp [hdR.ne']; ring
        have hle : -(60 * (bNum : ℝ) + 72 * d) / (25 * d) ≤ -((12 / 5 : ℝ) * z + 72 / 25) := by
          rw [ht]; linarith [hz.2]
        exact hle.trans (neg_le_abs _)
      · have h2R : (0 : ℝ) ≤ ((60 * aNum + 72 * (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2.le
        rw [hnatAbs, abs_of_nonneg h2R]; push_cast
        have ht : (60 * (aNum : ℝ) + 72 * d) / (25 * d) =
            (12 / 5 : ℝ) * ((aNum : ℝ) / d) + 72 / 25 := by field_simp [hdR.ne']; ring
        have hle : (60 * (aNum : ℝ) + 72 * d) / (25 * d) ≤ (12 / 5 : ℝ) * z + 72 / 25 := by
          rw [ht]; linarith [hz.1]
        exact hle.trans (le_abs_self _)
      · simp [abs_nonneg]
    exact mul_le_mul hexp_le (pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_anti₀ (coshLB_pos uMin) ((coshLB_mono_of_abs (by dsimp [uMin]; positivity) hu_le).trans
        (coshLB_le_cosh _))) 4) (by positivity) (inv_nonneg.mpr (expLB_pos (sq_nonneg _)).le)
  have hbound : ∫ z in ((aNum : ℝ) / d)..((bNum : ℝ) / d),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4 ≤
      ((bNum : ℝ) / d - (aNum : ℝ) / d) * ((expLB (zMin ^ 2))⁻¹ * (coshLB uMin)⁻¹ ^ 4) := by
    refine (intervalIntegral.integral_mono_on habR
      (integrable_exp_neg_sq_mul_inv_cosh_pow_four _ _).intervalIntegrable
      intervalIntegrable_const hpoint).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hd2_pos : (0 : ℝ) < (d ^ 2 : ℕ) := by positivity
  have hd25_pos : (0 : ℝ) < (25 * d : ℕ) := by positivity
  have hden_pos : 0 < lhsDenNat aNum bNum d := by
    have he : 0 < expLBNum (zMinNat aNum bNum ^ 2) (d ^ 2) := by dsimp [expLBNum]; positivity
    have hc : 0 < coshLBNum (uMinNat aNum bNum d) (25 * d) := by dsimp [coshLBNum]; positivity
    dsimp [lhsDenNat]; positivity
  have hrat : ((bNum : ℝ) / d - (aNum : ℝ) / d) * ((expLB (zMin ^ 2))⁻¹ * (coshLB uMin)⁻¹ ^ 4) =
      (lhsNumNat aNum bNum d : ℝ) / (lhsDenNat aNum bNum d : ℝ) := by
    have hexp_eq : expLB (zMin ^ 2) =
        (expLBNum (zMinNat aNum bNum ^ 2) (d ^ 2) : ℝ) / (expLBDen (d ^ 2) : ℝ) := by
      rw [show zMin ^ 2 = ((zMinNat aNum bNum ^ 2 : ℕ) : ℝ) / ((d ^ 2 : ℕ) : ℝ) by
        dsimp [zMin]; push_cast; ring]
      dsimp [expLB, expLBNum, expLBDen]; push_cast; field_simp [hd2_pos.ne']; ring
    have hcosh_eq : coshLB uMin =
        (coshLBNum (uMinNat aNum bNum d) (25 * d) : ℝ) / (coshLBDen (25 * d) : ℝ) := by
      rw [show uMin = ((uMinNat aNum bNum d : ℕ) : ℝ) / ((25 * d : ℕ) : ℝ) by
        dsimp [uMin]; push_cast; rfl]
      dsimp [coshLB, coshLBNum, coshLBDen]; push_cast; field_simp [hd25_pos.ne']; ring
    have hw : ((bNum - aNum).natAbs : ℝ) = (bNum : ℝ) - aNum := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
        abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hab))]
    rw [hexp_eq, hcosh_eq, inv_div, inv_div, div_pow]; dsimp [lhsNumNat, lhsDenNat]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hw]
    have heN0 : (expLBNum (zMinNat aNum bNum ^ 2) (d ^ 2) : ℝ) ≠ 0 := by
      dsimp [expLBNum]; positivity
    have hcN0 : (coshLBNum (uMinNat aNum bNum d) (25 * d) : ℝ) ≠ 0 := by
      dsimp [coshLBNum]; positivity
    field_simp [hdR.ne', heN0, hcN0]
  have hceil_nat : 100000 * lhsNumNat aNum bNum d ≤
      lhsCeilNat aNum bNum d * lhsDenNat aNum bNum d := by
    dsimp [lhsCeilNat]
    have hdiv := Nat.div_add_mod (100000 * lhsNumNat aNum bNum d + lhsDenNat aNum bNum d - 1)
      (lhsDenNat aNum bNum d)
    have hmod := Nat.mod_lt (100000 * lhsNumNat aNum bNum d + lhsDenNat aNum bNum d - 1) hden_pos
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 100000 * lhsNumNat aNum bNum d +
      lhsDenNat aNum bNum d)]
  have hdZ : (0 : ℝ) < lhsDenNat aNum bNum d := Nat.cast_pos.mpr hden_pos
  exact hbound.trans (hrat.le.trans ((div_le_div_iff₀ hdZ (by norm_num : (0 : ℝ) < 100000)).mpr
    (by rw [mul_comm]; exact_mod_cast hceil_nat)))

private lemma abs_diff_le_uMaxNat (aMag bMag d : ℕ) :
    |3600 * (d : ℝ) - 4245 * aMag| ≤ uMaxNat aMag bMag d ∧
      |3600 * (d : ℝ) - 4242 * bMag| ≤ uMaxNat aMag bMag d := by
  dsimp [uMaxNat]
  have habs : ∀ x y : ℕ, |((x : ℝ) - y)| =
      ((if y ≤ x then x - y else y - x : ℕ) : ℝ) := fun x y ↦ by
    split_ifs with h
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.cast_sub (Nat.le_of_not_ge h), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_not_ge h)))]
  have h1 := habs (3600 * d) (4245 * aMag)
  have h2 := habs (3600 * d) (4242 * bMag)
  push_cast at h1 h2; rw [h1, h2]
  split_ifs <;> exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega)⟩

private lemma rhs_intervalIntegral_ge {aMag bMag d : ℕ} (hd : 0 < d) (hba : bMag ≤ aMag)
    (ha2 : aMag ^ 2 ≤ 2 * d ^ 2) (hu2 : uMaxNat aMag bMag d ≤ 5000 * d) :
    (rhsFloorNat aMag bMag d : ℝ) / 100000 ≤
      ∫ z in (-(aMag : ℝ) / d)..(-(bMag : ℝ) / d),
        Real.exp (-z ^ 2) *
          (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbaR : (bMag : ℝ) ≤ aMag := Nat.cast_le.mpr hba
  have habR : -(aMag : ℝ) / d ≤ -(bMag : ℝ) / d :=
    div_le_div_of_nonneg_right (by linarith) hdR.le
  set zMaxSq : ℝ := ((aMag ^ 2 : ℕ) : ℝ) / ((d ^ 2 : ℕ) : ℝ)
  set uMax : ℝ := (uMaxNat aMag bMag d : ℝ) / (2500 * d)
  have hzMax_le : zMaxSq ≤ 2 := by
    dsimp [zMaxSq]; rw [div_le_iff₀ (by positivity)]; exact_mod_cast ha2
  have huMax_le : uMax ≤ 2 := by
    dsimp [uMax]; rw [div_le_iff₀ (by positivity)]
    linarith [show (uMaxNat aMag bMag d : ℝ) ≤ 5000 * d by exact_mod_cast hu2]
  have hs_lo : (2121 / 1250 : ℝ) < (6 / 5 : ℝ) * Real.sqrt 2 := by
    linarith [lt_sqrt_of_sq_lt (by norm_num : (707 / 500 : ℝ) ^ 2 < 2)]
  have hs_hi : (6 / 5 : ℝ) * Real.sqrt 2 < (849 / 500 : ℝ) := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (283 / 200) ^ 2)]
  have hpoint : ∀ z ∈ Set.Icc (-(aMag : ℝ) / d) (-(bMag : ℝ) / d),
      (expUBUnit (zMaxSq / 2) ^ 2)⁻¹ * (coshUB uMax)⁻¹ ^ 4 ≤
        Real.exp (-z ^ 2) * (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4 := by
    intro z hz
    have hbz0 : z ≤ 0 := hz.2.trans (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) hdR.le)
    have hz_sq : z ^ 2 ≤ zMaxSq := by
      dsimp [zMaxSq]; push_cast; rw [← div_pow, show z ^ 2 = (-z) ^ 2 by ring]
      have hnd : -(aMag : ℝ) / d = -((aMag : ℝ) / d) := neg_div _ _
      exact pow_le_pow_left₀ (neg_nonneg.mpr hbz0) (by linarith [hz.1, hnd]) 2
    have hexp_ge := (inv_expPosUB_le_exp_neg (by dsimp [zMaxSq]; positivity) hzMax_le).trans
      (Real.exp_le_exp.mpr (neg_le_neg hz_sq))
    have ht_abs : |(6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25| ≤ uMax := by
      have ha_neg : -(aMag : ℝ) / d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hdR.le
      have hb_neg : -(bMag : ℝ) / d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hdR.le
      have hlo : (3600 * (d : ℝ) - 4245 * aMag) / (2500 * d) ≤
          (6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25 := by
        have h1 := mul_le_mul_of_nonpos_right hs_hi.le ha_neg
        have h2 := mul_le_mul_of_nonneg_left hz.1 (by positivity : 0 ≤ (6 / 5 : ℝ) * Real.sqrt 2)
        have h3 : (3600 * (d : ℝ) - 4245 * aMag) / (2500 * d) =
            (849 / 500 : ℝ) * (-(aMag : ℝ) / d) + 36 / 25 := by field_simp [hdR.ne']; ring
        linarith
      have hhi : (6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25 ≤
          (3600 * (d : ℝ) - 4242 * bMag) / (2500 * d) := by
        have h1 := mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ (6 / 5 : ℝ) * Real.sqrt 2)
        have h2 := mul_le_mul_of_nonpos_right hs_lo.le hb_neg
        have h3 : (3600 * (d : ℝ) - 4242 * bMag) / (2500 * d) =
            (2121 / 1250 : ℝ) * (-(bMag : ℝ) / d) + 36 / 25 := by field_simp [hdR.ne']; ring
        linarith
      have hu12 := abs_diff_le_uMaxNat aMag bMag d
      have hd25 : (0 : ℝ) < 2500 * d := by positivity
      have hlo_neg : -uMax ≤ (3600 * (d : ℝ) - 4245 * aMag) / (2500 * d) := by
        dsimp [uMax]; rw [← neg_div]
        exact div_le_div_of_nonneg_right (abs_le.mp hu12.1).1 hd25.le
      exact abs_le.mpr
        ⟨hlo_neg.trans hlo, hhi.trans (div_le_div_of_nonneg_right (abs_le.mp hu12.2).2 hd25.le)⟩
    exact mul_le_mul hexp_ge (pow_le_pow_left₀ (inv_nonneg.mpr (coshUB_pos uMax).le)
      (inv_anti₀ (Real.cosh_pos _) ((cosh_le_coshUB (ht_abs.trans huMax_le)).trans
        (coshUB_mono_of_abs (by dsimp [uMax]; positivity) ht_abs))) 4) (by positivity)
          (by positivity)
  have hbound : (-(bMag : ℝ) / d - -(aMag : ℝ) / d) *
        ((expUBUnit (zMaxSq / 2) ^ 2)⁻¹ * (coshUB uMax)⁻¹ ^ 4) ≤
      ∫ z in (-(aMag : ℝ) / d)..(-(bMag : ℝ) / d),
        Real.exp (-z ^ 2) * (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4 := by
    have hconst : (-(bMag : ℝ) / d - -(aMag : ℝ) / d) *
          ((expUBUnit (zMaxSq / 2) ^ 2)⁻¹ * (coshUB uMax)⁻¹ ^ 4) =
        ∫ _ in (-(aMag : ℝ) / d)..(-(bMag : ℝ) / d),
          (expUBUnit (zMaxSq / 2) ^ 2)⁻¹ * (coshUB uMax)⁻¹ ^ 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on habR intervalIntegrable_const
      (integrable_exp_neg_sq_mul_inv_cosh_pow_four _ _).intervalIntegrable hpoint
  have hd2_pos : (0 : ℝ) < (2 * d ^ 2 : ℕ) := by positivity
  have hd5000_pos : (0 : ℝ) < (5000 * d : ℕ) := by positivity
  have hcosh_eq : coshUB uMax =
      (2 * (coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) : ℝ) ^ 2 -
        (coshHalfUBDen (5000 * d) : ℝ) ^ 2) / ((coshHalfUBDen (5000 * d) : ℝ) ^ 2) := by
    have hu2eq : uMax / 2 = ((uMaxNat aMag bMag d : ℕ) : ℝ) / ((5000 * d : ℕ) : ℝ) := by
      dsimp [uMax]; push_cast; ring
    dsimp [coshUB]; rw [hu2eq]; dsimp [coshHalfUB, coshHalfUBNum, coshHalfUBDen]; push_cast
    field_simp [hd5000_pos.ne']; ring
  have hcDiff_pos : (coshHalfUBDen (5000 * d)) ^ 2 <
      2 * (coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d)) ^ 2 := by
    have hc_pos := coshUB_pos uMax
    have hcDiffR : (0 : ℝ) < 2 * (coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) : ℝ) ^ 2 -
        (coshHalfUBDen (5000 * d) : ℝ) ^ 2 :=
      (div_pos_iff_of_pos_right (by dsimp [coshHalfUBDen]; positivity)).mp (hcosh_eq ▸ hc_pos)
    exact_mod_cast (by linarith : (coshHalfUBDen (5000 * d) : ℝ) ^ 2 <
      2 * (coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) : ℝ) ^ 2)
  have hden_pos : 0 < rhsDenNat aMag bMag d := by
    have he : 0 < expUBUnitNum (aMag ^ 2) (2 * d ^ 2) := by dsimp [expUBUnitNum]; positivity
    have hcd : 0 < 2 * coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) ^ 2 -
        coshHalfUBDen (5000 * d) ^ 2 := Nat.sub_pos_of_lt hcDiff_pos
    dsimp [rhsDenNat]; positivity
  have hrat : (-(bMag : ℝ) / d - -(aMag : ℝ) / d) *
      ((expUBUnit (zMaxSq / 2) ^ 2)⁻¹ * (coshUB uMax)⁻¹ ^ 4) =
      (rhsNumNat aMag bMag d : ℝ) / (rhsDenNat aMag bMag d : ℝ) := by
    have hexp_eq : expUBUnit (zMaxSq / 2) ^ 2 =
        ((expUBUnitNum (aMag ^ 2) (2 * d ^ 2) : ℝ) ^ 2) /
          ((expUBUnitDen (2 * d ^ 2) : ℝ) ^ 2) := by
      rw [show zMaxSq / 2 = ((aMag ^ 2 : ℕ) : ℝ) / ((2 * d ^ 2 : ℕ) : ℝ) by
        dsimp [zMaxSq]; push_cast; ring]
      dsimp [expUBUnit, expUBUnitNum, expUBUnitDen]; push_cast; rw [div_pow]
      field_simp [hd2_pos.ne']; ring
    rw [hexp_eq, hcosh_eq, inv_div, inv_div, div_pow]; dsimp [rhsNumNat, rhsDenNat]
    have hcCast : ((2 * coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) ^ 2 -
        coshHalfUBDen (5000 * d) ^ 2 : ℕ) : ℝ) =
        2 * (coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) : ℝ) ^ 2 -
          (coshHalfUBDen (5000 * d) : ℝ) ^ 2 := by rw [Nat.cast_sub hcDiff_pos.le]; push_cast; rfl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hba, hcCast]
    have heN0 : (expUBUnitNum (aMag ^ 2) (2 * d ^ 2) : ℝ) ≠ 0 := by dsimp [expUBUnitNum]; positivity
    have hcD0 : 2 * (coshHalfUBNum (uMaxNat aMag bMag d) (5000 * d) : ℝ) ^ 2 -
        (coshHalfUBDen (5000 * d) : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcDiff_pos.ne')
    field_simp [hdR.ne', heN0, hcD0]; ring
  have hdZ : (0 : ℝ) < rhsDenNat aMag bMag d := Nat.cast_pos.mpr hden_pos
  exact ((div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100000) hdZ).mpr (by
    rw [mul_comm (rhsNumNat aMag bMag d : ℝ) 100000]
    exact_mod_cast Nat.div_mul_le_self (100000 * rhsNumNat aMag bMag d)
      (rhsDenNat aMag bMag d))).trans (hrat ▸ hbound)

end Quadrature

/-! ### Main Negativity and Non-Convexity Theorems -/

section MainResults

/-- Strict negativity of the second derivative of
`Papers.arxiv_2105_11272.qpskLowMutualInfo` at $\gamma = 36 / 25 \in (0, 3 / 2)$. -/
theorem deriv_deriv_qpskLowMutualInfo_neg_at :
    deriv (deriv qpskLowMutualInfo) (36 / 25 : ℝ) < 0 := by
  rw [(hasDerivAt_deriv_qpskLowMutualInfo (by norm_num : (0 : ℝ) < 36 / 25)).deriv]
  have hs1 : (2 : ℝ) * Real.sqrt (36 / 25) = 12 / 5 := by
    rw [show (36 / 25 : ℝ) = (6 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hs2 : (2 : ℝ) * Real.sqrt ((36 / 25 : ℝ) / 2) = (6 / 5 : ℝ) * Real.sqrt 2 := by
    rw [show (36 / 25 : ℝ) / 2 = (3 / 5) ^ 2 * 2 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  rw [hs1, hs2, show (2 : ℝ) * (36 / 25) = 72 / 25 by norm_num,
    show (2 : ℝ) * ((36 / 25 : ℝ) / 2) = 36 / 25 by norm_num,
    integral_inv_cosh_pow_four_eq_inv_sqrt_pi_mul,
    integral_inv_cosh_pow_four_eq_inv_sqrt_pi_mul]
  have hfine_lhs : ∫ z in (-29 / 20 : ℝ)..(-1 / 4),
        Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4 ≤
      ((natSum 36 (fun k ↦ lhsCeilNat (-87 + 2 * k) (-85 + 2 * k) 60) : ℕ) : ℝ) / 100000 := by
    let a : ℕ → ℝ := fun k ↦ (-87 + 2 * (k : ℝ)) / 60
    have hint : ∀ k < 36, IntervalIntegrable
        (fun z : ℝ ↦ Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4)
        volume (a k) (a (k + 1)) := fun _ _ ↦
      (integrable_exp_neg_sq_mul_inv_cosh_pow_four _ _).intervalIntegrable
    rw [show (-29 / 20 : ℝ) = a 0 by dsimp [a]; norm_num,
      show (-1 / 4 : ℝ) = a 36 by dsimp [a]; norm_num,
      ← intervalIntegral.sum_integral_adjacent_intervals hint, natSum_eq_finset]
    push_cast; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hle := lhs_intervalIntegral_le (aNum := -87 + 2 * k) (bNum := -85 + 2 * k) (d := 60)
      (by norm_num) (by omega) (Or.inl (by omega))
    rwa [show ((-87 + 2 * (k : ℤ) : ℤ) : ℝ) / (60 : ℕ) = a k by dsimp [a]; push_cast; ring,
      show ((-85 + 2 * (k : ℤ) : ℤ) : ℝ) / (60 : ℕ) = a (k + 1) by dsimp [a]; push_cast; ring]
      at hle
  have hc1 := lhs_intervalIntegral_le (aNum := -10) (bNum := -8) (d := 5)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hc2 := lhs_intervalIntegral_le (aNum := -32) (bNum := -29) (d := 20)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hc3 := lhs_intervalIntegral_le (aNum := -1) (bNum := 0) (d := 4)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hc4 := lhs_intervalIntegral_le (aNum := 0) (bNum := 1) (d := 2)
    (by norm_num) (by norm_num) (Or.inr (by norm_num))
  rw [show ((-10 : ℤ) : ℝ) / (5 : ℕ) = -2 by norm_num,
    show ((-8 : ℤ) : ℝ) / (5 : ℕ) = -8 / 5 by norm_num] at hc1
  rw [show ((-32 : ℤ) : ℝ) / (20 : ℕ) = -8 / 5 by norm_num,
    show ((-29 : ℤ) : ℝ) / (20 : ℕ) = -29 / 20 by norm_num] at hc2
  rw [show ((-1 : ℤ) : ℝ) / (4 : ℕ) = -1 / 4 by norm_num,
    show ((0 : ℤ) : ℝ) / (4 : ℕ) = 0 by norm_num] at hc3
  rw [show ((0 : ℤ) : ℝ) / (2 : ℕ) = 0 by norm_num,
    show ((1 : ℤ) : ℝ) / (2 : ℕ) = 1 / 2 by norm_num] at hc4
  have hlhs_num : (∫ z : ℝ, Real.exp (-z ^ 2) *
      (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) ≤ 17090 / 100000 := by
    rw [lhs_split_integral]
    have hsum_R : ((natSum 36 (fun k ↦ lhsCeilNat (-87 + 2 * k) (-85 + 2 * k) 60) +
        lhsCeilNat (-10) (-8) 5 + lhsCeilNat (-32) (-29) 20 +
        lhsCeilNat (-1) 0 4 + lhsCeilNat 0 1 2 : ℕ) : ℝ) ≤ 17078 := by
      exact_mod_cast lhs_cert_ineq
    push_cast at hsum_R; have ht := lhs_tails_le; linarith
  have hfine_rhs : ((natSum 36 (fun k ↦ rhsFloorNat (112 - 3 * k) (109 - 3 * k) 80) : ℕ) : ℝ) /
        100000 ≤
      ∫ z in (-7 / 5 : ℝ)..(-1 / 20), Real.exp (-z ^ 2) *
        (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4 := by
    let a : ℕ → ℝ := fun k ↦ -((112 - 3 * k : ℕ) : ℝ) / 80
    have hint : ∀ k < 36, IntervalIntegrable
        (fun z : ℝ ↦ Real.exp (-z ^ 2) *
          (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4)
        volume (a k) (a (k + 1)) := fun _ _ ↦
      (integrable_exp_neg_sq_mul_inv_cosh_pow_four _ _).intervalIntegrable
    rw [show (-7 / 5 : ℝ) = a 0 by dsimp [a]; norm_num,
      show (-1 / 20 : ℝ) = a 36 by dsimp [a]; norm_num,
      ← intervalIntegral.sum_integral_adjacent_intervals hint, natSum_eq_finset]
    push_cast; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hgr := rhs_grid_ok k hk
    have hge := rhs_intervalIntegral_ge (aMag := 112 - 3 * k) (bMag := 109 - 3 * k) (d := 80)
      (by norm_num) (by omega) hgr.1 hgr.2
    simpa [a, show 112 - 3 * (k + 1) = 109 - 3 * k by omega] using hge
  have hrhs_sub : ∫ z in (-7 / 5 : ℝ)..(-1 / 20),
        Real.exp (-z ^ 2) * (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4 ≤
      (∫ z : ℝ, Real.exp (-z ^ 2) *
        (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_le_integral
      (integrable_exp_neg_sq_mul_inv_cosh_pow_four _ _) (ae_of_all _ fun _ ↦ by positivity)
  have hrhs_num : (35304 / 100000 : ℝ) ≤
      (∫ z : ℝ, Real.exp (-z ^ 2) *
        (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4) := by
    have hsum_R : (35304 : ℝ) ≤
        ((natSum 36 (fun k ↦ rhsFloorNat (112 - 3 * k) (109 - 3 * k) 80) : ℕ) : ℝ) := by
      exact_mod_cast rhs_cert_ineq
    linarith [hfine_rhs, hrhs_sub]
  have hpi_inv : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hlog2 : 0 < 2 / Real.log 2 := div_pos two_pos (Real.log_pos one_lt_two)
  have hstrict : (∫ z : ℝ, Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) <
      (1 / 2 : ℝ) * (∫ z : ℝ, Real.exp (-z ^ 2) *
        (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4) := by linarith
  have hdiff_factor : (Real.sqrt Real.pi)⁻¹ *
        (∫ z : ℝ, Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) -
      (1 / 2 : ℝ) * ((Real.sqrt Real.pi)⁻¹ *
        (∫ z : ℝ, Real.exp (-z ^ 2) *
          (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4)) =
      (Real.sqrt Real.pi)⁻¹ *
        ((∫ z : ℝ, Real.exp (-z ^ 2) * (Real.cosh ((12 / 5 : ℝ) * z + 72 / 25))⁻¹ ^ 4) -
          (1 / 2 : ℝ) * (∫ z : ℝ, Real.exp (-z ^ 2) *
            (Real.cosh ((6 / 5 : ℝ) * Real.sqrt 2 * z + 36 / 25))⁻¹ ^ 4)) := by ring
  rw [hdiff_factor]
  exact mul_neg_of_pos_of_neg hlog2 (mul_neg_of_pos_of_neg hpi_inv (by linarith))

/-- Disproof of convexity of `Papers.arxiv_2105_11272.qpskLowMutualInfo` on
$[0, 3 / 2]$ (refuting the Section I, Fig. 2 claim of convexity on $\gamma \in [0, 1.5]$). -/
theorem not_convexOn_qpskLowMutualInfo_Icc_three_halves :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) (3 / 2)) qpskLowMutualInfo := by
  intro hconv
  have hconv_Ioo : ConvexOn ℝ (Set.Ioo (0 : ℝ) (3 / 2)) qpskLowMutualInfo :=
    hconv.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 (3 / 2))
  have hmono : MonotoneOn (deriv qpskLowMutualInfo) (Set.Ioo (0 : ℝ) (3 / 2)) :=
    hconv_Ioo.monotoneOn_deriv fun x hx ↦ (hasDerivAt_qpskLowMutualInfo hx.1).differentiableAt
  have hmem : (36 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩
  have hderiv2 := hasDerivAt_deriv_qpskLowMutualInfo hmem.1
  have htend : Tendsto (slope (deriv qpskLowMutualInfo) (36 / 25)) (𝓝[>] (36 / 25))
      (𝓝 (deriv (deriv qpskLowMutualInfo) (36 / 25))) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp hderiv2
    rw [← hderiv2.deriv] at hd
    exact hd.mono_left (nhdsWithin_mono (36 / 25) fun y hy ↦ ne_of_gt hy)
  have hev : ∀ᶠ y in 𝓝[>] (36 / 25 : ℝ), 0 ≤ slope (deriv qpskLowMutualInfo) (36 / 25) y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hmem.1 hmem.2),
      self_mem_nhdsWithin] with y hy_mem hy_gt
    have hy_gt' : (36 / 25 : ℝ) < y := hy_gt
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono hmem hy_mem hy_gt'.le)) (sub_pos.mpr hy_gt').le
  exact not_lt_of_ge (ge_of_tendsto htend hev) deriv_deriv_qpskLowMutualInfo_neg_at

end MainResults

end

end Papers.arxiv_2105_11272
