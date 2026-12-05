module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.Combinatorics
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer Polynomials and Hyperspherical Harmonic Addition Theorem

Formalizes the Gegenbauer polynomial three-term recurrence, uniform bound on `[-1, 1]`,
cosine-power expansion in Gegenbauer polynomials, and hyperspherical harmonic addition theorem.

## Main declarations

* `Papers.arxiv_2106_04487.alphaOfDim`, `Papers.arxiv_2106_04487.gegenbauerEval`,
  `Papers.arxiv_2106_04487.gegenbauerEval_zero`,
  `Papers.arxiv_2106_04487.gegenbauerEval_one`,
  `Papers.arxiv_2106_04487.gegenbauerEval_recurrence`: dimension parameter
  `\alpha = d/2 - 1`, evaluation `C_k^{(\alpha)}(x)`, and three-term recurrence.
* `Papers.arxiv_2106_04487.gegenbauerEval_one_eq_choose`,
  `Papers.arxiv_2106_04487.abs_gegenbauerEval_le_choose`: value at `1` and uniform bound
  `|C_k^{(\alpha)}(x)| \le \binom{k+d-3}{k}` for `x \in [-1, 1]`.
* `Papers.arxiv_2106_04487.risingFactorialReal`,
  `Papers.arxiv_2106_04487.cosChangeCoeff`,
  `Papers.arxiv_2106_04487.cosChangeCoeff_nonneg`,
  `Papers.arxiv_2106_04487.pow_eq_sum_cosChangeCoeff_mul_gegenbauerEval`,
  `Papers.arxiv_2106_04487.sum_abs_cosChangeCoeff_mul_gegenbauerEval_one`: cosine-power
  expansion `t^i = \sum_{k=0}^i \mathcal{A}_{ki} C_k^{(\alpha)}(t)`.
* `Papers.arxiv_2106_04487.harmonicBasis`,
  `Papers.arxiv_2106_04487.sphericalHarmonicEval`,
  `Papers.arxiv_2106_04487.sphericalHarmonicAt`,
  `Papers.arxiv_2106_04487.additionNormConst`,
  `Papers.arxiv_2106_04487.gegenbauerEval_inner_eq_additionNormConst_mul_sum`: hyperspherical
  harmonic addition theorem `C_k^{(\alpha)}(\langle u, v \rangle) = Z_k^{(\alpha)}
  \sum_{h \in \mathcal{H}_k} Y_k^h(u) Y_k^h(v)`.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - `\label{sec:gegenbauer}` & Eq. (13) (`\label{eq:additiontheorem}`, lines 652–673): `alphaOfDim`,
    `gegenbauerEval`, `gegenbauerEval_recurrence`, `additionNormConst`,
    `gegenbauerEval_inner_eq_additionNormConst_mul_sum`.
  - `\label{lem:error}` proof ingredient (lines 383–385): `gegenbauerEval_one_eq_choose`,
    `abs_gegenbauerEval_le_choose`.
  - Eqs. (17)–(18) (`\label{eq:coschange}`, lines 908–917, 947–951): `risingFactorialReal`,
    `cosChangeCoeff`, `pow_eq_sum_cosChangeCoeff_mul_gegenbauerEval`,
    `sum_abs_cosChangeCoeff_mul_gegenbauerEval_one`.

## Source notes

* In `neurips_2021.tex` line 914 (Eq. (18)), the denominator of `\mathcal{A}_{ki}` prints
  `(i - k)/2` without the factorial symbol; `cosChangeCoeff` restores `((i - k)/2)!` (see
  `README.md#formalization-notes`).
-/

public section

open Finset
open scoped RealInnerProductSpace Nat

namespace Papers.arxiv_2106_04487

section Gegenbauer

/-- Dimension-dependent Gegenbauer parameter `\alpha = d/2 - 1`. -/
noncomputable def alphaOfDim (d : ℕ) : ℝ :=
  ((d : ℝ) - 2) / 2

/-- Unfolding equation for `alphaOfDim`. -/
theorem alphaOfDim_def (d : ℕ) : alphaOfDim d = ((d : ℝ) - 2) / 2 := by
  rfl

/-- Positivity `0 < alphaOfDim d` for ambient dimensions `d ≥ 3`. -/
theorem alphaOfDim_pos {d : ℕ} (hd : 3 ≤ d) : 0 < alphaOfDim d := by
  unfold alphaOfDim
  have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Evaluation `C_k^{(\alpha)}(x)` of the `k`-th Gegenbauer polynomial with parameter
`\alpha = d/2 - 1` at `x : ℝ`. -/
noncomputable def gegenbauerEval (d k : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k).eval x

/-- Unfolding equation for `gegenbauerEval`. -/
theorem gegenbauerEval_def (d k : ℕ) (x : ℝ) :
    gegenbauerEval d k x = (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k).eval x := by
  rfl

@[simp]
theorem gegenbauerEval_zero (d : ℕ) (x : ℝ) : gegenbauerEval d 0 x = 1 := by
  simp [gegenbauerEval]

@[simp]
theorem gegenbauerEval_one (d : ℕ) (x : ℝ) : gegenbauerEval d 1 x = 2 * alphaOfDim d * x := by
  simp [gegenbauerEval]

/-- Three-term recurrence for Gegenbauer polynomials: for `n ≥ 2`,
`C_n^\alpha(x) = [2x(n+\alpha-1) C_{n-1}^\alpha(x) - (n+2\alpha-2) C_{n-2}^\alpha(x)] / n`. -/
theorem gegenbauerEval_recurrence (d n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    gegenbauerEval d n x =
      (2 * x * ((n : ℝ) + alphaOfDim d - 1) * gegenbauerEval d (n - 1) x -
        ((n : ℝ) + 2 * alphaOfDim d - 2) * gegenbauerEval d (n - 2) x) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold gegenbauerEval
  rw [Polynomial.gegenbauerPoly_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Nat.add_sub_cancel]
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  push_cast
  field_simp [hm2]
  ring

/-- Value of `C_k^{(\alpha)}(1)` in `d ≥ 3` dimensions: `C_k^{(d/2-1)}(1) = \binom{k+d-3}{k}`. -/
theorem gegenbauerEval_one_eq_choose {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    gegenbauerEval d k 1 = ((k + d - 3).choose k : ℝ) := by
  unfold gegenbauerEval
  rw [Polynomial.eval_one_gegenbauerPoly]
  have harg : (k : ℝ) + 2 * alphaOfDim d - 1 = ((k + d - 3 : ℕ) : ℝ) := by
    unfold alphaOfDim
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [harg, Ring.choose_natCast]

/-- Uniform bound on `[-1, 1]` in `d ≥ 3` dimensions: `|C_k^{(\alpha)}(x)| ≤ \binom{k+d-3}{k}`. -/
theorem abs_gegenbauerEval_le_choose {d : ℕ} (hd : 3 ≤ d) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |gegenbauerEval d k x| ≤ ((k + d - 3).choose k : ℝ) := by
  calc |gegenbauerEval d k x|
      ≤ gegenbauerEval d k 1 :=
        Polynomial.abs_gegenbauerPoly_eval_le_eval_one (alphaOfDim_pos hd) k hx
    _ = ((k + d - 3).choose k : ℝ) := gegenbauerEval_one_eq_choose hd k

end Gegenbauer

section CosinePowerExpansion

/-- Rising factorial (Pochhammer symbol) `(\alpha)_m = \prod_{s=0}^{m-1} (\alpha + s)`. -/
def risingFactorialReal (a : ℝ) (m : ℕ) : ℝ :=
  ∏ s ∈ Finset.range m, (a + (s : ℝ))

/-- Unfolding equation for `risingFactorialReal`. -/
theorem risingFactorialReal_def (a : ℝ) (m : ℕ) :
    risingFactorialReal a m = ∏ s ∈ Finset.range m, (a + (s : ℝ)) := by
  rfl

@[simp]
theorem risingFactorialReal_zero (a : ℝ) : risingFactorialReal a 0 = 1 := by
  simp [risingFactorialReal]

/-- Step identity `(\alpha)_{m+1} = (\alpha)_m (\alpha + m)` for the rising factorial. -/
theorem risingFactorialReal_succ (a : ℝ) (m : ℕ) :
    risingFactorialReal a (m + 1) = risingFactorialReal a m * (a + (m : ℝ)) := by
  simp [risingFactorialReal, Finset.prod_range_succ]

/-- Positivity `0 < (\alpha)_m` for `0 < \alpha`. -/
theorem risingFactorialReal_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < risingFactorialReal a m := by
  unfold risingFactorialReal
  refine Finset.prod_pos fun s _ ↦ ?_
  have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  linarith

private lemma gamma_add_nat_div_gamma_eq_risingFactorial {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + (m : ℝ)) / Real.Gamma a = risingFactorialReal a m := by
  induction m with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos ha).ne']
  | succ m ih =>
    have ham : 0 < a + (m : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one ham.ne',
      show (a + (m : ℝ)) * Real.Gamma (a + (m : ℝ)) / Real.Gamma a =
        (Real.Gamma (a + (m : ℝ)) / Real.Gamma a) * (a + (m : ℝ)) by ring,
      ih, risingFactorialReal_succ]

/-- Expansion coefficients `\mathcal{A}_{ki}` expressing `t^i` as a linear combination of
Gegenbauer polynomials `C_k^{(\alpha)}(t)`:
`\mathcal{A}_{ki} = i! (\alpha + k) / (2^i ((i-k)/2)! (\alpha)_{(i+k)/2 + 1})` when `k ≤ i` and
`k ≡ i (mod 2)`, and `0` otherwise. -/
noncomputable def cosChangeCoeff (d k i : ℕ) : ℝ :=
  if k ≤ i ∧ (i - k) % 2 = 0 then
    (i.factorial : ℝ) * (alphaOfDim d + (k : ℝ)) /
      ((2 : ℝ) ^ i * (((i - k) / 2).factorial : ℝ) *
        risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1))
  else 0

/-- Unfolding equation for `cosChangeCoeff`. -/
theorem cosChangeCoeff_def (d k i : ℕ) :
    cosChangeCoeff d k i =
      if k ≤ i ∧ (i - k) % 2 = 0 then
        (i.factorial : ℝ) * (alphaOfDim d + (k : ℝ)) /
          ((2 : ℝ) ^ i * (((i - k) / 2).factorial : ℝ) *
            risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1))
      else 0 := by
  rfl

/-- Vanishing of `cosChangeCoeff d k i` when `k > i` or `i - k` is odd. -/
theorem cosChangeCoeff_of_not {d k i : ℕ} (h : ¬ (k ≤ i ∧ (i - k) % 2 = 0)) :
    cosChangeCoeff d k i = 0 := by
  simp [cosChangeCoeff, h]

/-- Nonnegativity `0 ≤ cosChangeCoeff d k i` for `d ≥ 3`. -/
theorem cosChangeCoeff_nonneg {d : ℕ} (hd : 3 ≤ d) (k i : ℕ) : 0 ≤ cosChangeCoeff d k i := by
  unfold cosChangeCoeff
  split_ifs with h
  · have hα : 0 < alphaOfDim d := alphaOfDim_pos hd
    have hnum : 0 ≤ (i.factorial : ℝ) * (alphaOfDim d + (k : ℝ)) := by positivity
    have hden : 0 < (2 : ℝ) ^ i * (((i - k) / 2).factorial : ℝ) *
        risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1) :=
      mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (risingFactorialReal_pos hα _)
    exact div_nonneg hnum hden.le
  · exact le_rfl

/-- Monomial expansion in Gegenbauer polynomials: for `d ≥ 3`, `i : ℕ`, and `t : ℝ`,
`t^i = \sum_{k=0}^i \mathcal{A}_{ki} C_k^{(\alpha)}(t)`. -/
theorem pow_eq_sum_cosChangeCoeff_mul_gegenbauerEval {d : ℕ} (hd : 3 ≤ d) (i : ℕ) (t : ℝ) :
    t ^ i = ∑ k ∈ Finset.range (i + 1), cosChangeCoeff d k i * gegenbauerEval d k t := by
  have hα : 0 < alphaOfDim d := alphaOfDim_pos hd
  rw [Polynomial.pow_eq_sum_gegenbauerPoly_filter hα i t, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  split_ifs with hdvd
  · have hpar : (i - k) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have heven_sum : 2 ∣ i + k := by omega
    have hdiv : ((i + k : ℕ) : ℝ) / 2 + 1 = (((i + k) / 2 + 1 : ℕ) : ℝ) := by
      obtain ⟨q, hq⟩ := heven_sum
      rw [hq, Nat.mul_div_right q (by norm_num)]
      push_cast
      ring
    have hΓ : Real.Gamma (alphaOfDim d + ((i + k : ℕ) : ℝ) / 2 + 1) =
        Real.Gamma (alphaOfDim d) * risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1) := by
      rw [add_assoc (alphaOfDim d), hdiv,
        ← gamma_add_nat_div_gamma_eq_risingFactorial hα ((i + k) / 2 + 1),
        mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hα).ne']
    unfold cosChangeCoeff gegenbauerEval
    simp only [hki, hpar, and_self, ↓reduceIte]
    rw [hΓ]
    have hΓ0 : Real.Gamma (alphaOfDim d) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
    have hfac : (((i - k) / 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrf : risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1) ≠ 0 :=
      (risingFactorialReal_pos hα _).ne'
    field_simp [hΓ0, h2i, hfac, hrf]
    ring
  · have hpar : (i - k) % 2 ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    rw [cosChangeCoeff_of_not (by omega), zero_mul]

/-- Absolute normalization identity at `t = 1`: for `d ≥ 3` and `i : ℕ`,
`\sum_{k=0}^i |\mathcal{A}_{ki} C_k^{(\alpha)}(1)| = 1`. -/
theorem sum_abs_cosChangeCoeff_mul_gegenbauerEval_one {d : ℕ} (hd : 3 ≤ d) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), |cosChangeCoeff d k i * gegenbauerEval d k 1| = 1 := by
  have hnonneg : ∀ k ∈ Finset.range (i + 1),
      |cosChangeCoeff d k i * gegenbauerEval d k 1| =
        cosChangeCoeff d k i * gegenbauerEval d k 1 := by
    intro k _
    apply abs_of_nonneg
    refine mul_nonneg (cosChangeCoeff_nonneg hd k i) ?_
    rw [gegenbauerEval_one_eq_choose hd k]
    exact Nat.cast_nonneg _
  rw [Finset.sum_congr rfl hnonneg, ← pow_eq_sum_cosChangeCoeff_mul_gegenbauerEval hd i 1, one_pow]

end CosinePowerExpansion

section SphericalHarmonicAddition

/-- Dimension of `sphericalHarmonicLpSubmodule` in `ℝ^d` equals `harmonicDim d k`. -/
theorem finrank_sphericalHarmonicLpSubmodule_eq {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (σ := Fin d) k) =
      harmonicDim d k := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
    finrank_harmonicSubmodule_eq_harmonicDim hd k]

/-- Canonical `L²(S^{d-1})` orthonormal basis of degree-`k` hyperspherical harmonics indexed by
`Fin (harmonicDim d k)` for `1 ≤ d`. -/
noncomputable def harmonicBasis {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    OrthonormalBasis (Fin (harmonicDim d k)) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (σ := Fin d) k) :=
  (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (σ := Fin d) k)).reindex
    (finCongr (finrank_sphericalHarmonicLpSubmodule_eq hd k))

/-- Unfolding equation for `harmonicBasis`. -/
theorem harmonicBasis_def {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    harmonicBasis hd k =
      (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (σ := Fin d) k)).reindex
        (finCongr (finrank_sphericalHarmonicLpSubmodule_eq hd k)) := by
  rfl

/-- Pointwise evaluation `Y_k^h(u)` of the `h`-th canonical degree-`k` hyperspherical harmonic
at a unit vector `u ∈ S^{d-1}`. -/
noncomputable def sphericalHarmonicEval {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (h : Fin (harmonicDim d k))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ((MvPolynomial.sphericalHarmonicEquivLp k).symm (harmonicBasis hd k h) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) u

/-- Unfolding equation for `sphericalHarmonicEval`. -/
theorem sphericalHarmonicEval_def {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (h : Fin (harmonicDim d k))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphericalHarmonicEval hd k h u =
      ((MvPolynomial.sphericalHarmonicEquivLp k).symm (harmonicBasis hd k h) :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) u := by
  rfl

/-- Normalization constant `Z_k^{(\alpha)} = \binom{k+d-3}{k} / |\mathcal{H}_k|` relating the
Gegenbauer polynomial `C_k^{(\alpha)}(\cos \gamma)` to the orthonormal hyperspherical harmonic
addition sum `\sum_{h \in \mathcal{H}_k} Y_k^h(u) Y_k^h(v)`. -/
noncomputable def additionNormConst (d k : ℕ) : ℝ :=
  ((k + d - 3).choose k : ℝ) / (harmonicDim d k : ℝ)

/-- Unfolding equation for `additionNormConst`. -/
theorem additionNormConst_def (d k : ℕ) :
    additionNormConst d k = ((k + d - 3).choose k : ℝ) / (harmonicDim d k : ℝ) := by
  rfl

@[simp]
theorem additionNormConst_zero (d : ℕ) : additionNormConst d 0 = 1 := by
  simp [additionNormConst]

/-- Positivity `0 < additionNormConst d k` for `d ≥ 3`. -/
theorem additionNormConst_pos {d : ℕ} (hd : 3 ≤ d) (k : ℕ) : 0 < additionNormConst d k := by
  unfold additionNormConst
  refine div_pos ?_ (Nat.cast_pos.mpr (harmonicDim_pos (by omega) k))
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Hyperspherical harmonic addition theorem: for `d ≥ 3` and unit vectors `u, v ∈ S^{d-1}`,
`C_k^{(\alpha)}(\langle u, v \rangle) = Z_k^{(\alpha)} \sum_{h \in \mathcal{H}_k}
Y_k^h(u) Y_k^h(v)`. -/
theorem gegenbauerEval_inner_eq_additionNormConst_mul_sum {d : ℕ} (hd : 3 ≤ d) (k : ℕ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gegenbauerEval d k ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ =
      additionNormConst d k *
        ∑ h : Fin (harmonicDim d k),
          sphericalHarmonicEval (by omega) k h u *
            sphericalHarmonicEval (by omega) k h v := by
  have hsum :
      ∑ h : Fin (harmonicDim d k),
        sphericalHarmonicEval (by omega) k h u * sphericalHarmonicEval (by omega) k h v =
      (MvPolynomial.zonalHarmonic k v :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) u := by
    unfold sphericalHarmonicEval
    rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis k (harmonicBasis (by omega) k) v u]
  rw [hsum,
    InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly (by omega) k v u]
  rw [Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hd k]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hdim : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) : ℝ) =
      (harmonicDim d k : ℝ) := by
    exact_mod_cast finrank_harmonicSubmodule_eq_harmonicDim (by omega) k
  have hdim_ne : (harmonicDim d k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (harmonicDim_pos (by omega) k).ne'
  have h1_eq : (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval 1 =
      ((k + d - 3).choose k : ℝ) := gegenbauerEval_one_eq_choose hd k
  have h1_ne : ((k + d - 3).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  unfold additionNormConst gegenbauerEval alphaOfDim
  rw [hdim, h1_eq]
  field_simp [hdim_ne, h1_ne]

/-- Unit direction vector `v / ‖v‖` on the unit sphere `S^{d-1}` for `v ≠ 0`. -/
noncomputable def unitSphereDir {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- Unfolding equation for the ambient vector of `unitSphereDir`. -/
theorem unitSphereDir_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
    (unitSphereDir v hv : EuclideanSpace ℝ (Fin d)) = ‖v‖⁻¹ • v := by
  rfl

/-- Normalized inner product `⟪u / ‖u‖, v / ‖v‖⟫ = ⟪u, v⟫ / (‖u‖ * ‖v‖)` for nonzero vectors. -/
theorem inner_unitSphereDir_eq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ⟪(unitSphereDir u hu : EuclideanSpace ℝ (Fin d)),
      (unitSphereDir v hv : EuclideanSpace ℝ (Fin d))⟫ = ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
  unfold unitSphereDir
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

/-- Canonical north-pole unit vector `(1, 0, …, 0) ∈ S^{d-1}` for `1 ≤ d`. -/
noncomputable def northPoleSphere {d : ℕ} (hd : 1 ≤ d) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩

/-- Unfolding equation for the ambient vector of `northPoleSphere`. -/
theorem northPoleSphere_def {d : ℕ} (hd : 1 ≤ d) :
    (northPoleSphere hd : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  rfl

/-- Angular hyperspherical harmonic `Y_k^h(\mathbf{r})` evaluated on `x ∈ ℝ^d` via its unit
direction `x / ‖x‖ ∈ S^{d-1}` for `x ≠ 0` (and at `northPoleSphere hd` at `x = 0`, where `k = 0` is
constant and all `k ≥ 1` multipole radial factors vanish). -/
noncomputable def sphericalHarmonicAt {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (h : Fin (harmonicDim d k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hx : x = 0 then sphericalHarmonicEval hd k h (northPoleSphere hd)
  else sphericalHarmonicEval hd k h (unitSphereDir x hx)

/-- Unfolding equation for `sphericalHarmonicAt`. -/
theorem sphericalHarmonicAt_def {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (h : Fin (harmonicDim d k))
    (x : EuclideanSpace ℝ (Fin d)) :
    sphericalHarmonicAt hd k h x =
      if hx : x = 0 then sphericalHarmonicEval hd k h (northPoleSphere hd)
      else sphericalHarmonicEval hd k h (unitSphereDir x hx) := by
  rfl

/-- Directional evaluation of `sphericalHarmonicAt` at any nonzero vector `x ≠ 0`. -/
theorem sphericalHarmonicAt_of_ne_zero {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (h : Fin (harmonicDim d k))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    sphericalHarmonicAt hd k h x = sphericalHarmonicEval hd k h (unitSphereDir x hx) := by
  simp [sphericalHarmonicAt, hx]

/-- Degree-zero addition identity `\sum_{h \in \mathcal{H}_0} Y_0^h(u) Y_0^h(v) = 1` for all
`u, v ∈ ℝ^d` (including `u = 0` or `v = 0`). -/
theorem sum_sphericalHarmonicAt_zero_eq_one {d : ℕ} (hd : 3 ≤ d)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ h : Fin (harmonicDim d 0),
      sphericalHarmonicAt (by omega) 0 h u * sphericalHarmonicAt (by omega) 0 h v = 1 := by
  let su : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    if hu : u = 0 then northPoleSphere (by omega) else unitSphereDir u hu
  let sv : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    if hv : v = 0 then northPoleSphere (by omega) else unitSphereDir v hv
  have hsu : ∀ h : Fin (harmonicDim d 0),
      sphericalHarmonicAt (by omega) 0 h u = sphericalHarmonicEval (by omega) 0 h su := by
    intro h; unfold sphericalHarmonicAt su; split_ifs <;> rfl
  have hsv : ∀ h : Fin (harmonicDim d 0),
      sphericalHarmonicAt (by omega) 0 h v = sphericalHarmonicEval (by omega) 0 h sv := by
    intro h; unfold sphericalHarmonicAt sv; split_ifs <;> rfl
  have hadd := gegenbauerEval_inner_eq_additionNormConst_mul_sum hd 0 su sv
  rw [gegenbauerEval_zero, additionNormConst_zero, one_mul] at hadd
  simpa [hsu, hsv] using hadd.symm

/-- Hyperspherical harmonic addition theorem on nonzero vectors `u, v ∈ ℝ^d`. -/
theorem gegenbauerEval_cosAngle_eq_additionNormConst_mul_sum_sphericalHarmonicAt {d : ℕ}
    (hd : 3 ≤ d) (k : ℕ) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (hv : v ≠ 0) :
    gegenbauerEval d k (⟪u, v⟫ / (‖u‖ * ‖v‖)) =
      additionNormConst d k *
        ∑ h : Fin (harmonicDim d k),
          sphericalHarmonicAt (by omega) k h u * sphericalHarmonicAt (by omega) k h v := by
  rw [← inner_unitSphereDir_eq u v hu hv,
    gegenbauerEval_inner_eq_additionNormConst_mul_sum hd k (unitSphereDir u hu)
      (unitSphereDir v hv)]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sphericalHarmonicAt_of_ne_zero (by omega) k h hu,
    sphericalHarmonicAt_of_ne_zero (by omega) k h hv]

end SphericalHarmonicAddition

end Papers.arxiv_2106_04487
