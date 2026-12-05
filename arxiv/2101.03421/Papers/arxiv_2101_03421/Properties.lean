module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2101_03421.Preliminaries
public import Papers.arxiv_2101_03421.SeriesSymmetry

/-!
# Analytic and Series Properties of $Lz(a, b)$ and $lz(a, b)$ (`arXiv:2101.03421`)

This module formalizes analytic and series properties of the logarithmic integrals $lz(a, b)$ and
$Lz(a, b)$ from Section 4 of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`):
- the Bose-Einstein integral representation
  $Lz(a, 1) = \frac{(-1)^a}{a!} \int_0^\infty \frac{z^a}{e^z - 1}\,dz = (-1)^a \zeta(a + 1)$
  via the exponential change of variables $t = 1 - e^{-z}$;
- the depth-$2$ specialization $Lz(2, 1) = \zeta(3)$ and
  $Lz(1, 2) = \frac{1}{2} \sum_{n=2}^\infty \frac{S_n^{(2)}}{n} = \zeta(2, 1)$, recovering Euler's
  identity $\zeta(3) = \zeta(2, 1)$ from $Lz(2, 1) = Lz(1, 2)$;
- the Laplace-Gamma integral identity $\int_0^\infty (-z)^{a-1} e^{-nz}\,dz =
  (-1)^{a-1} (a - 1)! / n^a$ and the general series representation
  $Lz(a, b) = \frac{(-1)^{a + b - 1}}{b!} \sum_{n=b}^\infty \frac{S_n^{(b)}}{n^a}$;
- the trigonometric change of variables $t = \sin^2(\theta)$ on $(0, \pi / 2)$ for both
  $lz(a, b)$ and $Lz(a, b)$.

## Main declarations

- `Papers.«arxiv-2101.03421».integrableOn_pow_div_exp_sub_one`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_right_eq_bose_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_right_eq_zeta`,
  `Papers.«arxiv-2101.03421».ofReal_nielsenLz_one_right_eq_riemannZeta`,
  `Papers.«arxiv-2101.03421».bose_integral_div_factorial_eq_zeta`,
  `Papers.«arxiv-2101.03421».bose_integral_eq_factorial_mul_zeta`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_left_eq_zeta`: Bose-Einstein integral and Riemann zeta
  evaluations of
  $Lz(a, 1)$ and $Lz(1, b)$.
- `Papers.«arxiv-2101.03421».nielsenLz_two_one_eq_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_two_one_eq_zeta_three`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_two_eq_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_two_eq_tsum_compHarmonicSum`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_two_eq_multipleZeta`,
  `Papers.«arxiv-2101.03421».zeta_three_eq_multipleZeta_two_one`: integral, harmonic-series, and MZV
  evaluations at $(a, b) = (2, 1)$ and $(1, 2)$ yielding $\zeta(3) = \zeta(2, 1)$.
- `Papers.«arxiv-2101.03421».integral_pow_mul_exp_neg_nat_mul`,
  `Papers.«arxiv-2101.03421».integral_neg_pow_mul_exp_neg_nat_mul`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_tsum_compHarmonicSum`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_tsum_compHarmonicSum_left`: Laplace integral identities
  and composition
  harmonic series representations of $Lz(a, b)$.
- `Papers.«arxiv-2101.03421».integrableOn_trig_lzIntegral`,
  `Papers.«arxiv-2101.03421».lzIntegral_eq_trig_integral`,
  `Papers.«arxiv-2101.03421».integrableOn_trig_nielsenLz`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_trig_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_trig_integral_cos_div_sin`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_trig_integral_left`: trigonometric integral
  representations of
  $lz(a, b)$ and $Lz(a, b)$ on $(0, \pi / 2)$.

## Source correspondence

Corresponds to Section 4 (`Properties of Lz(a,b) and lz(a,b)`) of
`Integral_Representation_zeta.tex` (`arXiv:2101.03421`):
- Proposition 2 (lines 443--448): `Papers.«arxiv-2101.03421».integrableOn_pow_div_exp_sub_one`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_right_eq_bose_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_right_eq_zeta`,
  `Papers.«arxiv-2101.03421».ofReal_nielsenLz_one_right_eq_riemannZeta`,
  `Papers.«arxiv-2101.03421».bose_integral_div_factorial_eq_zeta`,
  `Papers.«arxiv-2101.03421».bose_integral_eq_factorial_mul_zeta`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_left_eq_zeta`.
- Example 9 (lines 502--527): `Papers.«arxiv-2101.03421».nielsenLz_two_one_eq_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_two_one_eq_zeta_three`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_two_eq_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_two_eq_tsum_compHarmonicSum`,
  `Papers.«arxiv-2101.03421».nielsenLz_one_two_eq_multipleZeta`,
  `Papers.«arxiv-2101.03421».zeta_three_eq_multipleZeta_two_one`.
- Theorem 10 integral-to-series bridge (lines 543--568):
  `Papers.«arxiv-2101.03421».integral_pow_mul_exp_neg_nat_mul`,
  `Papers.«arxiv-2101.03421».integral_neg_pow_mul_exp_neg_nat_mul`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_tsum_compHarmonicSum`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_tsum_compHarmonicSum_left`.
- Proposition 4 (lines 577--585): `Papers.«arxiv-2101.03421».integrableOn_trig_lzIntegral`,
  `Papers.«arxiv-2101.03421».lzIntegral_eq_trig_integral`,
  `Papers.«arxiv-2101.03421».integrableOn_trig_nielsenLz`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_trig_integral`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_trig_integral_cos_div_sin`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_trig_integral_left`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_03421

open MeasureTheory Set

section BoseIntegralAndZeta

private lemma image_one_sub_exp_neg_Ioi :
    (fun z : ℝ ↦ 1 - Real.exp (-z)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  refine ⟨fun ⟨z, hz, h⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · subst h
    have hexp1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith [Real.exp_pos (-z)]⟩
  · refine ⟨-Real.log (1 - t), neg_pos.mpr (Real.log_neg (by linarith) (by linarith)), ?_⟩
    rw [neg_neg, Real.exp_log (by linarith)]
    ring

private lemma hasDerivWithinAt_one_sub_exp_neg_Ioi :
    ∀ z ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-z)) (Ioi 0) z :=
  fun z _ ↦ ((((hasDerivAt_neg z).exp).const_sub 1).congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_one_sub_exp_neg_Ioi :
    InjOn (fun z : ℝ ↦ 1 - Real.exp (-z)) (Ioi 0) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective (by linarith))

private lemma exp_neg_div_one_sub_exp_neg {z : ℝ} (hz : 0 < z) :
    Real.exp (-z) / (1 - Real.exp (-z)) = (Real.exp z - 1)⁻¹ := by
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  have hden1 : 1 - Real.exp (-z) ≠ 0 := by
    have hexp_lt : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hden2 : Real.exp z - 1 ≠ 0 := by linarith
  have hprod : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_eq_iff hden1]
  apply mul_right_cancel₀ hden2
  calc
    Real.exp (-z) * (Real.exp z - 1)
      = 1 - Real.exp (-z) := by
        linear_combination hprod
    _ = (Real.exp z - 1)⁻¹ * (1 - Real.exp (-z)) * (Real.exp z - 1) := by
        rw [mul_right_comm, inv_mul_cancel₀ hden2, one_mul]

/-- For every integer $a \ge 1$, the Bose-Einstein integrand $z \mapsto z^a / (e^z - 1)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_pow_div_exp_sub_one {a : ℕ} (ha : 1 ≤ a) :
    IntegrableOn (fun z : ℝ ↦ z ^ a / (Real.exp z - 1)) (Ioi 0) := by
  have hbase := integrableOn_log_pow_mul_log_one_sub_pow_div (a := 0) ha
  rw [← image_one_sub_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_one_sub_exp_neg_Ioi injOn_one_sub_exp_neg_Ioi] at hbase
  have hmul := hbase.const_mul ((-1 : ℝ) ^ a)
  refine IntegrableOn.congr_fun hmul (fun z hz ↦ ?_) measurableSet_Ioi
  have hz0 : 0 < z := mem_Ioi.mp hz
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos (-z)), pow_zero, one_mul, sub_sub_cancel,
    Real.log_exp]
  have hneg : (-z) ^ a = (-1 : ℝ) ^ a * z ^ a := by
    rw [← mul_pow]
    congr 1
    ring
  have hsign : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (-1 : ℝ) ^ a * (Real.exp (-z) * ((-z) ^ a / (1 - Real.exp (-z))))
      = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) *
          (z ^ a * (Real.exp (-z) / (1 - Real.exp (-z)))) := by
        rw [hneg]
        ring
    _ = z ^ a / (Real.exp z - 1) := by
        rw [hsign, one_mul, exp_neg_div_one_sub_exp_neg hz0, div_eq_mul_inv]

/-- Bose-Einstein integral representation: for every integer $a \ge 1$,
$$Lz(a, 1) = \frac{(-1)^a}{a!} \int_0^\infty \frac{z^a}{e^z - 1}\,dz.$$ -/
theorem nielsenLz_one_right_eq_bose_integral {a : ℕ} (ha : 1 ≤ a) :
    nielsenLz a 1 =
      (-1 : ℝ) ^ a / (a.factorial : ℝ) *
        ∫ z in Ioi (0 : ℝ), z ^ a / (Real.exp z - 1) := by
  rw [nielsenLz_eq_integral_right ha le_rfl]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [← image_one_sub_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_one_sub_exp_neg_Ioi injOn_one_sub_exp_neg_Ioi]
  have heq :
      (∫ z in Ioi (0 : ℝ),
          |Real.exp (-z)| •
            (Real.log (1 - Real.exp (-z)) ^ 0 *
              Real.log (1 - (1 - Real.exp (-z))) ^ a / (1 - Real.exp (-z)))) =
        (-1 : ℝ) ^ a * ∫ z in Ioi (0 : ℝ), z ^ a / (Real.exp z - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz0 : 0 < z := mem_Ioi.mp hz
    simp only [smul_eq_mul, abs_of_pos (Real.exp_pos (-z)), pow_zero, one_mul, sub_sub_cancel,
      Real.log_exp]
    have hneg : (-z) ^ a = (-1 : ℝ) ^ a * z ^ a := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hneg, show Real.exp (-z) * (((-1 : ℝ) ^ a * z ^ a) / (1 - Real.exp (-z))) =
      (-1 : ℝ) ^ a * (z ^ a * (Real.exp (-z) / (1 - Real.exp (-z)))) by ring,
      exp_neg_div_one_sub_exp_neg hz0, div_eq_mul_inv]
  rw [heq, mul_div_right_comm]

/-- Complex Riemann zeta evaluation: for every integer $a \ge 1$,
$(Lz(a, 1) : \mathbb{C}) = (-1)^a \zeta(a + 1)$. -/
theorem ofReal_nielsenLz_one_right_eq_riemannZeta {a : ℕ} (ha : 1 ≤ a) :
    (nielsenLz a 1 : ℂ) = (-1 : ℂ) ^ a * riemannZeta ((a + 1 : ℕ) : ℂ) := by
  rw [nielsenLz_eq_multipleZeta ha le_rfl]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by omega)]

/-- Real Riemann zeta evaluation: for every integer $a \ge 1$,
$Lz(a, 1) = (-1)^a \,\mathrm{Re}\,\zeta(a + 1)$. -/
theorem nielsenLz_one_right_eq_zeta {a : ℕ} (ha : 1 ≤ a) :
    nielsenLz a 1 = (-1 : ℝ) ^ a * (riemannZeta ((a + 1 : ℕ) : ℂ)).re := by
  rw [nielsenLz_eq_multipleZeta ha le_rfl]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero]
  rw [← Complex.ofReal_re (MultipleZeta.multipleZeta [a + 1]),
    MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by omega)]

/-- For every integer $a \ge 1$,
$$\frac{(-1)^a}{a!} \int_0^\infty \frac{z^a}{e^z - 1}\,dz = (-1)^a \,\mathrm{Re}\,\zeta(a + 1).$$ -/
theorem bose_integral_div_factorial_eq_zeta {a : ℕ} (ha : 1 ≤ a) :
    (-1 : ℝ) ^ a / (a.factorial : ℝ) *
        (∫ z in Ioi (0 : ℝ), z ^ a / (Real.exp z - 1)) =
      (-1 : ℝ) ^ a * (riemannZeta ((a + 1 : ℕ) : ℂ)).re := by
  rw [← nielsenLz_one_right_eq_bose_integral ha, nielsenLz_one_right_eq_zeta ha]

/-- Unsigned Bose-Einstein zeta integral identity: for every integer $a \ge 1$,
$$\int_0^\infty \frac{z^a}{e^z - 1}\,dz = a! \,\mathrm{Re}\,\zeta(a + 1).$$ -/
theorem bose_integral_eq_factorial_mul_zeta {a : ℕ} (ha : 1 ≤ a) :
    (∫ z in Ioi (0 : ℝ), z ^ a / (Real.exp z - 1)) =
      (a.factorial : ℝ) * (riemannZeta ((a + 1 : ℕ) : ℂ)).re := by
  have h := bose_integral_div_factorial_eq_zeta ha
  have hsign : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  rw [div_mul_eq_mul_div, div_eq_iff hfac] at h
  exact mul_left_cancel₀ hsign (by linear_combination h)

/-- Symmetric companion evaluation: for every integer $b \ge 1$,
$Lz(1, b) = (-1)^b \,\mathrm{Re}\,\zeta(b + 1)$. -/
theorem nielsenLz_one_left_eq_zeta {b : ℕ} (hb : 1 ≤ b) :
    nielsenLz 1 b = (-1 : ℝ) ^ b * (riemannZeta ((b + 1 : ℕ) : ℂ)).re := by
  rw [nielsenLz_symm, nielsenLz_one_right_eq_zeta hb]

end BoseIntegralAndZeta

section EulerIdentityExample

/-- Explicit logarithmic integral representation at $(a, b) = (2, 1)$:
$$Lz(2, 1) = \int_0^1 \frac{\log(t)\,\log(1 - t)}{t}\,dt.$$ -/
theorem nielsenLz_two_one_eq_integral :
    nielsenLz 2 1 = ∫ t in Ioo (0 : ℝ) 1, Real.log t * Real.log (1 - t) / t := by
  rw [nielsenLz_eq_integral_left (by omega) le_rfl]
  norm_num

/-- Evaluation $Lz(2, 1) = \mathrm{Re}\,\zeta(3)$. -/
theorem nielsenLz_two_one_eq_zeta_three :
    nielsenLz 2 1 = (riemannZeta (3 : ℂ)).re := by
  simpa using nielsenLz_one_right_eq_zeta (a := 2) (by omega)

/-- Explicit logarithmic integral representation at $(a, b) = (1, 2)$:
$$Lz(1, 2) = \frac{1}{2} \int_0^1 \frac{\log^2(1 - t)}{t}\,dt.$$ -/
theorem nielsenLz_one_two_eq_integral :
    nielsenLz 1 2 = (2 : ℝ)⁻¹ * ∫ t in Ioo (0 : ℝ) 1, Real.log (1 - t) ^ 2 / t := by
  rw [nielsenLz_eq_integral_left le_rfl (by omega)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.factorial_two,
    Nat.cast_ofNat, div_eq_inv_mul]

/-- Evaluation $Lz(1, 2) = \zeta(2, 1)$ as a depth-$2$ multiple zeta value. -/
theorem nielsenLz_one_two_eq_multipleZeta :
    nielsenLz 1 2 = MultipleZeta.multipleZeta [2, 1] := by
  rw [nielsenLz_eq_multipleZeta le_rfl (by omega)]
  norm_num

/-- Composition-harmonic series representation at $(a, b) = (1, 2)$:
$$Lz(1, 2) = \frac{1}{2} \sum_{n=0}^{\infty} \frac{S_{n + 2}^{(2)}}{n + 2}.$$ -/
theorem nielsenLz_one_two_eq_tsum_compHarmonicSum :
    nielsenLz 1 2 =
      (2 : ℝ)⁻¹ * ∑' n : ℕ, compHarmonicSum 2 (n + 2) / ((n + 2 : ℕ) : ℝ) := by
  rw [nielsenLz_one_two_eq_multipleZeta,
    ← tsum_compHarmonicSum_two_div_two_eq_multipleZeta_two_one.1]

/-- Euler's identity $\mathrm{Re}\,\zeta(3) = \zeta(2, 1)$ deduced from the symmetry
$Lz(2, 1) = Lz(1, 2)$. -/
theorem zeta_three_eq_multipleZeta_two_one :
    (riemannZeta (3 : ℂ)).re = MultipleZeta.multipleZeta [2, 1] := by
  rw [← nielsenLz_two_one_eq_zeta_three, nielsenLz_symm 2 1, nielsenLz_one_two_eq_multipleZeta]

end EulerIdentityExample

section SeriesIntegralRepresentation

/-- Laplace-Gamma integral identity: for positive integers $a, n \ge 1$,
$$\int_0^\infty z^{a - 1} e^{-n z}\,dz = \frac{(a - 1)!}{n^a}.$$ -/
theorem integral_pow_mul_exp_neg_nat_mul {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∫ z in Ioi (0 : ℝ), z ^ (a - 1) * Real.exp (-(n : ℝ) * z)) =
      ((a - 1).factorial : ℝ) / (n : ℝ) ^ a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi ha_pos hn_pos
  have hcongr :
      (∫ z in Ioi (0 : ℝ), z ^ (a - 1) * Real.exp (-(n : ℝ) * z)) =
        ∫ z in Ioi (0 : ℝ), z ^ ((a : ℝ) - 1) * Real.exp (-((n : ℝ) * z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have hexp : (a : ℝ) - 1 = ((a - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub ha, Nat.cast_one]
    rw [hexp, Real.rpow_natCast, neg_mul]
  rw [hcongr, hgamma, Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl,
    Real.Gamma_nat_eq_factorial, inv_mul_eq_div]

/-- Signed Laplace-Gamma integral identity: for positive integers $a, n \ge 1$,
$$\int_0^\infty (-z)^{a - 1} e^{-n z}\,dz = (-1)^{a - 1} \frac{(a - 1)!}{n^a}.$$ -/
theorem integral_neg_pow_mul_exp_neg_nat_mul {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∫ z in Ioi (0 : ℝ), (-z) ^ (a - 1) * Real.exp (-(n : ℝ) * z)) =
      (-1 : ℝ) ^ (a - 1) * (((a - 1).factorial : ℝ) / (n : ℝ) ^ a) := by
  rw [← integral_pow_mul_exp_neg_nat_mul ha hn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  have hneg : (-z) ^ (a - 1) = (-1 : ℝ) ^ (a - 1) * z ^ (a - 1) := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hneg, mul_assoc]

/-- Series representation of $Lz(a, b)$ in terms of composition-harmonic sums $S_{n + b}^{(b)}$:
for positive integers $a, b \ge 1$,
$$Lz(a, b) = \frac{(-1)^{a + b - 1}}{b!} \sum_{n=0}^{\infty} \frac{S_{n + b}^{(b)}}{(n + b)^a}.$$ -/
theorem nielsenLz_eq_tsum_compHarmonicSum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (-1 : ℝ) ^ (a + b - 1) / (b.factorial : ℝ) *
        ∑' n : ℕ, compHarmonicSum b (n + b) / ((n + b : ℕ) : ℝ) ^ a := by
  rw [nielsenLz_eq_multipleZeta ha hb, ← tsum_compHarmonicSum_div_factorial_eq_multipleZeta hb ha,
    div_eq_mul_inv, mul_assoc]

/-- Symmetric series representation of $Lz(a, b)$ in terms of $S_{n + a}^{(a)}$:
for positive integers $a, b \ge 1$,
$$Lz(a, b) = \frac{(-1)^{a + b - 1}}{a!} \sum_{n=0}^{\infty} \frac{S_{n + a}^{(a)}}{(n + a)^b}.$$ -/
theorem nielsenLz_eq_tsum_compHarmonicSum_left {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (-1 : ℝ) ^ (a + b - 1) / (a.factorial : ℝ) *
        ∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) ^ b := by
  rw [nielsenLz_symm, nielsenLz_eq_tsum_compHarmonicSum hb ha, add_comm b a]

end SeriesIntegralRepresentation

section TrigonometricSubstitution

private lemma sin_pos_and_cos_pos_of_mem_Ioo_half_pi {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ ∧ 0 < Real.cos θ :=
  ⟨Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩⟩

private lemma image_sin_sq_Ioo_half_pi :
    (fun θ : ℝ ↦ Real.sin θ ^ 2) '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨θ, hθ, h⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · subst h
    obtain ⟨hsin, hcos⟩ := sin_pos_and_cos_pos_of_mem_Ioo_half_pi hθ
    have hsq := Real.sin_sq_add_cos_sq θ
    exact ⟨sq_pos_of_pos hsin, by nlinarith [sq_pos_of_pos hcos]⟩
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr h0
    have hsqrt_lt : Real.sqrt t < 1 := by
      simpa using Real.sqrt_lt_sqrt h0.le h1
    refine ⟨Real.arcsin (Real.sqrt t),
      ⟨Real.arcsin_pos.mpr hsqrt_pos, Real.arcsin_lt_pi_div_two.mpr hsqrt_lt⟩, ?_⟩
    rw [Real.sin_arcsin (by linarith) hsqrt_lt.le, Real.sq_sqrt h0.le]

private lemma hasDerivWithinAt_sin_sq_Ioo_half_pi :
    ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ)
        (Ioo 0 (Real.pi / 2)) θ :=
  fun θ _ ↦
    (((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_sin_sq_Ioo_half_pi :
    InjOn (fun θ : ℝ ↦ Real.sin θ ^ 2) (Ioo 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hsq
  obtain ⟨hsin₁, _⟩ := sin_pos_and_cos_pos_of_mem_Ioo_half_pi hθ₁
  obtain ⟨hsin₂, _⟩ := sin_pos_and_cos_pos_of_mem_Ioo_half_pi hθ₂
  have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := (sq_eq_sq₀ hsin₁.le hsin₂.le).mp hsq
  exact Real.strictMonoOn_sin.injOn
    ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
    ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ hsin_eq

private lemma trig_lz_pullback_eq (a b : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    |2 * Real.sin θ * Real.cos θ| •
        (Real.log (Real.sin θ ^ 2) ^ a * Real.log (1 - Real.sin θ ^ 2) ^ b) =
      (2 : ℝ) ^ (a + b + 1) *
        (Real.sin θ * Real.cos θ * Real.log (Real.sin θ) ^ a * Real.log (Real.cos θ) ^ b) := by
  obtain ⟨hsin, hcos⟩ := sin_pos_and_cos_pos_of_mem_Ioo_half_pi hθ
  have hderiv_pos : 0 < 2 * Real.sin θ * Real.cos θ := by positivity
  have hcos_sq : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [smul_eq_mul, abs_of_pos hderiv_pos, hcos_sq, Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat, mul_pow, pow_add, pow_one]
  ring

/-- For all natural numbers $a, b \in \mathbb{N}$, the trigonometric logarithmic integrand
$\theta \mapsto \sin(\theta)\cos(\theta)\log^a(\sin\theta)\log^b(\cos\theta)$ is integrable on
$(0, \pi / 2)$. -/
theorem integrableOn_trig_lzIntegral (a b : ℕ) :
    IntegrableOn
      (fun θ : ℝ ↦
        Real.sin θ * Real.cos θ * Real.log (Real.sin θ) ^ a * Real.log (Real.cos θ) ^ b)
      (Ioo 0 (Real.pi / 2)) := by
  have hbase := integrableOn_lzIntegral a b
  rw [← image_sin_sq_Ioo_half_pi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo_half_pi injOn_sin_sq_Ioo_half_pi] at hbase
  have hpow : (2 : ℝ) ^ (a + b + 1) ≠ 0 := by positivity
  refine IntegrableOn.congr_fun (hbase.const_mul (((2 : ℝ) ^ (a + b + 1))⁻¹))
    (fun θ hθ ↦ ?_) measurableSet_Ioo
  rw [trig_lz_pullback_eq a b hθ, inv_mul_cancel_left₀ hpow]

/-- Trigonometric integral representation of $lz(a, b)$: for all $a, b \in \mathbb{N}$,
$$lz(a, b) = 2^{a + b + 1} \int_0^{\pi / 2} \sin(\theta)\cos(\theta)
  \log^a(\sin\theta)\log^b(\cos\theta)\,d\theta.$$ -/
theorem lzIntegral_eq_trig_integral (a b : ℕ) :
    lzIntegral a b =
      (2 : ℝ) ^ (a + b + 1) *
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          Real.sin θ * Real.cos θ * Real.log (Real.sin θ) ^ a * Real.log (Real.cos θ) ^ b := by
  rw [lzIntegral_def, ← image_sin_sq_Ioo_half_pi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo_half_pi injOn_sin_sq_Ioo_half_pi,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ trig_lz_pullback_eq a b hθ

private lemma trig_nielsenLz_pullback_eq {a b : ℕ} (hb : 1 ≤ b) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    |2 * Real.sin θ * Real.cos θ| •
        (Real.log (Real.sin θ ^ 2) ^ (b - 1) * Real.log (1 - Real.sin θ ^ 2) ^ a /
          Real.sin θ ^ 2) =
      (2 : ℝ) ^ (a + b) *
        (Real.cot θ * Real.log (Real.sin θ) ^ (b - 1) * Real.log (Real.cos θ) ^ a) := by
  obtain ⟨hsin, hcos⟩ := sin_pos_and_cos_pos_of_mem_Ioo_half_pi hθ
  have hderiv_pos : 0 < 2 * Real.sin θ * Real.cos θ := by positivity
  have hsin_ne : Real.sin θ ≠ 0 := hsin.ne'
  have hcos_sq : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [smul_eq_mul, abs_of_pos hderiv_pos, hcos_sq, Real.log_pow, Real.log_pow,
    Real.cot_eq_cos_div_sin]
  simp only [Nat.cast_ofNat, mul_pow]
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ a = (2 : ℝ) ^ (a + b) := by
    calc
      (2 : ℝ) * (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ a
        = (2 : ℝ) ^ (1 + (b - 1) + a) := by rw [pow_add, pow_add, pow_one]
      _ = (2 : ℝ) ^ (a + b) := by congr 1; omega
  calc
    2 * Real.sin θ * Real.cos θ *
        ((2 ^ (b - 1) * Real.log (Real.sin θ) ^ (b - 1)) *
          (2 ^ a * Real.log (Real.cos θ) ^ a) / Real.sin θ ^ 2)
      = ((2 : ℝ) * (2 : ℝ) ^ (b - 1) * (2 : ℝ) ^ a) *
          ((Real.sin θ * Real.cos θ / Real.sin θ ^ 2) *
            Real.log (Real.sin θ) ^ (b - 1) * Real.log (Real.cos θ) ^ a) := by ring
    _ = (2 : ℝ) ^ (a + b) *
          (Real.cos θ / Real.sin θ * Real.log (Real.sin θ) ^ (b - 1) *
            Real.log (Real.cos θ) ^ a) := by
          rw [hpow]
          congr 3
          field_simp [hsin_ne]

/-- For positive integers $a, b \ge 1$, the cotangent-logarithmic integrand
$\theta \mapsto \cot(\theta)\log^{b-1}(\sin\theta)\log^a(\cos\theta)$ is integrable on
$(0, \pi / 2)$. -/
theorem integrableOn_trig_nielsenLz {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntegrableOn
      (fun θ : ℝ ↦
        Real.cot θ * Real.log (Real.sin θ) ^ (b - 1) * Real.log (Real.cos θ) ^ a)
      (Ioo 0 (Real.pi / 2)) := by
  have hbase := integrableOn_log_pow_mul_log_one_sub_pow_div (a := b - 1) ha
  rw [← image_sin_sq_Ioo_half_pi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo_half_pi injOn_sin_sq_Ioo_half_pi] at hbase
  have hpow : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  refine IntegrableOn.congr_fun (hbase.const_mul (((2 : ℝ) ^ (a + b))⁻¹))
    (fun θ hθ ↦ ?_) measurableSet_Ioo
  rw [trig_nielsenLz_pullback_eq hb hθ, inv_mul_cancel_left₀ hpow]

/-- Trigonometric integral representation of $Lz(a, b)$: for positive integers $a, b \ge 1$,
$$Lz(a, b) = \frac{2^{a + b}}{a!\,(b - 1)!}
  \int_0^{\pi / 2} \cot(\theta)\log^{b - 1}(\sin\theta)\log^a(\cos\theta)\,d\theta.$$ -/
theorem nielsenLz_eq_trig_integral {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (2 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * ((b - 1).factorial : ℝ)) *
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          Real.cot θ * Real.log (Real.sin θ) ^ (b - 1) * Real.log (Real.cos θ) ^ a := by
  rw [nielsenLz_eq_integral_right ha hb, ← image_sin_sq_Ioo_half_pi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo_half_pi injOn_sin_sq_Ioo_half_pi]
  have heq :
      (∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          |2 * Real.sin θ * Real.cos θ| •
            (Real.log (Real.sin θ ^ 2) ^ (b - 1) * Real.log (1 - Real.sin θ ^ 2) ^ a /
              Real.sin θ ^ 2)) =
        (2 : ℝ) ^ (a + b) *
          ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
            Real.cot θ * Real.log (Real.sin θ) ^ (b - 1) * Real.log (Real.cos θ) ^ a := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ trig_nielsenLz_pullback_eq hb hθ
  rw [heq, mul_div_right_comm]

/-- Trigonometric integral representation of $Lz(a, b)$ written with $\cos(\theta) / \sin(\theta)$:
for positive integers $a, b \ge 1$,
$$Lz(a, b) = \frac{2^{a + b}}{a!\,(b - 1)!}
  \int_0^{\pi / 2} \frac{\cos(\theta)}{\sin(\theta)}
    \log^{b - 1}(\sin\theta)\log^a(\cos\theta)\,d\theta.$$ -/
theorem nielsenLz_eq_trig_integral_cos_div_sin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (2 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * ((b - 1).factorial : ℝ)) *
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          (Real.cos θ / Real.sin θ) * Real.log (Real.sin θ) ^ (b - 1) *
            Real.log (Real.cos θ) ^ a := by
  rw [nielsenLz_eq_trig_integral ha hb]
  simp_rw [Real.cot_eq_cos_div_sin]

/-- Swapped trigonometric integral representation of $Lz(a, b)$: for positive integers $a, b \ge 1$,
$$Lz(a, b) = \frac{2^{a + b}}{(a - 1)!\,b!}
  \int_0^{\pi / 2} \cot(\theta)\log^{a - 1}(\sin\theta)\log^b(\cos\theta)\,d\theta.$$ -/
theorem nielsenLz_eq_trig_integral_left {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      (2 : ℝ) ^ (a + b) / (((a - 1).factorial : ℝ) * (b.factorial : ℝ)) *
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          Real.cot θ * Real.log (Real.sin θ) ^ (a - 1) * Real.log (Real.cos θ) ^ b := by
  rw [nielsenLz_symm, nielsenLz_eq_trig_integral hb ha, add_comm b a, mul_comm (b.factorial : ℝ)]

end TrigonometricSubstitution

end Papers.arxiv_2101_03421
