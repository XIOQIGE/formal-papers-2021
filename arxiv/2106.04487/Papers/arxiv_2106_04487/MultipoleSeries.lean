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

public import Papers.arxiv_2106_04487.GegenbauerHarmonics
public import Papers.arxiv_2106_04487.BellDerivatives
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Generalized Multipole Transfer Coefficients and Finite Taylor Rearrangement

Formalizes the law-of-cosines perturbation parameter `\varepsilon`, the transfer coefficients
`\overline{\mathcal{T}}_{k,j,m}^{(\alpha)}` and `\mathcal{T}_{k,j,m}^{(\alpha)}`, the radial
multipole terms and series, the Gegenbauer-binomial absolute majorant, and the finite-order
Taylor-to-Gegenbauer rearrangement (Section A.2, Eqs. (16)–(19)) of Ryan, Ament, Gomes, and Damle,
*The Fast Kernel Transform* (`arXiv:2106.04487v1`).

## Main declarations

* `Papers.arxiv_2106_04487.epsOfAngle`,
  `Papers.arxiv_2106_04487.norm_sub_eq_mul_sqrt_one_add_eps`: perturbation parameter
  `\varepsilon = (r'/r)(r'/r - 2\cos\gamma)` and the Euclidean law of cosines
  `‖u - v‖ = r √(1 + \varepsilon)`.
* `Papers.arxiv_2106_04487.tBarCoeff`, `Papers.arxiv_2106_04487.tCoeff`: transfer coefficients
  `\overline{\mathcal{T}}_{k,j,m}^{(\alpha)}` and `\mathcal{T}_{k,j,m}^{(\alpha)}` restoring
  `\binom{n}{2n-j}` from Eq. (16).
* `Papers.arxiv_2106_04487.radialGegenbauerTerm`,
  `Papers.arxiv_2106_04487.radialHarmonicTerm`,
  `Papers.arxiv_2106_04487.radialHarmonicPartial`,
  `Papers.arxiv_2106_04487.radialGegenbauerPartial`,
  `Papers.arxiv_2106_04487.radialHarmonicSeries`,
  `Papers.arxiv_2106_04487.radialGegenbauerSeries`,
  `Papers.arxiv_2106_04487.literalKdefTerm`: radial terms, partial sums, full series, and the
  literal `\label{eq:kdef}` sum starting at `m = 1`.
* `Papers.arxiv_2106_04487.gegenbauer_binomial_abs_bound`,
  `Papers.arxiv_2106_04487.taylor_partial_eq_gegenbauer_rearranged`: finite-order rearrangement
  and majorant bound for Section A.2 Eqs. (16)–(19).

## Source notes

* In `arXiv:2106.04487v1`, Eq. (7) (`\label{eq:kdef}`, line 337) and line 885 start the inner
  derivative sum at `m = 1`, omitting the `n = 0` (`k = 0, j = 0`) Taylor constant term `K(r)`;
  `radialHarmonicTerm` and `radialGegenbauerTerm` include `K(r)` at `(k, j) = (0, 0)`.
* Line 1048 of `neurips_2021.tex` omits the binomial coefficient `\binom{n}{2n-j}` from Eq. (16);
  `tBarCoeff` restores `(n.choose (2 * n - j) : ℝ)`.
-/

public section

open Finset
open scoped RealInnerProductSpace Nat

namespace Papers.arxiv_2106_04487

section LawOfCosinesAndPerturbation

/-- Perturbation parameter `\varepsilon = (r' / r)(r' / r - 2 \cos \gamma)` (Section 3.4). -/
noncomputable def epsOfAngle (r' r cosGamma : ℝ) : ℝ :=
  (r' / r) * (r' / r - 2 * cosGamma)

/-- Unfolding equation for `epsOfAngle`. -/
theorem epsOfAngle_def (r' r cosGamma : ℝ) :
    epsOfAngle r' r cosGamma = (r' / r) * (r' / r - 2 * cosGamma) := by
  rfl

/-- **Law of cosines in `ℝ^d`**: for `u, v : EuclideanSpace ℝ (Fin d)` with `r = ‖v‖ > 0`,
`r' = ‖u‖`, and `cosGamma = if r' = 0 then 0 else ⟪u, v⟫ / (r' * r)`,
`1 + \varepsilon ≥ 0` and `‖u - v‖ = r * √(1 + \varepsilon)`. -/
theorem norm_sub_eq_mul_sqrt_one_add_eps {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (hv : v ≠ 0) :
    let r : ℝ := ‖v‖
    let r' : ℝ := ‖u‖
    let cosGamma : ℝ := if r' = 0 then 0 else ⟪u, v⟫ / (r' * r)
    0 ≤ 1 + epsOfAngle r' r cosGamma ∧
      ‖u - v‖ = r * Real.sqrt (1 + epsOfAngle r' r cosGamma) := by
  intro r r' cosGamma
  have hr : 0 < r := norm_pos_iff.mpr hv
  have hr_ne : r ≠ 0 := hr.ne'
  have hnorm_sq : ‖u - v‖ ^ 2 = r ^ 2 * (1 + epsOfAngle r' r cosGamma) := by
    rw [norm_sub_sq_real]
    unfold epsOfAngle
    dsimp only [r, r', cosGamma]
    by_cases hu : ‖u‖ = 0
    · have hu0 : u = 0 := norm_eq_zero.mp hu
      subst hu0
      simp
    · simp only [hu, ↓reduceIte]
      field_simp [hr_ne, hu]
      ring
  have hnonneg : 0 ≤ 1 + epsOfAngle r' r cosGamma := by
    have h1 : 0 ≤ r ^ 2 * (1 + epsOfAngle r' r cosGamma) := by
      rw [← hnorm_sq]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos hr)
  refine ⟨hnonneg, ?_⟩
  have hsq : (r * Real.sqrt (1 + epsOfAngle r' r cosGamma)) ^ 2 = ‖u - v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg, hnorm_sq]
  have hpos_rhs : 0 ≤ r * Real.sqrt (1 + epsOfAngle r' r cosGamma) :=
    mul_nonneg hr.le (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (u - v)]

end LawOfCosinesAndPerturbation

section TransferCoefficients

/-- Dimension-dependent transfer coefficient `\overline{\mathcal{T}}_{k,j,m}^{(\alpha)}`
(Section A.2, line 1048, restoring the binomial factor `\binom{n}{2n-j}` from Eq. (16)):
`\overline{\mathcal{T}}_{k,j,m}^{(\alpha)} =
  \sum_{n = \max((j+k)/2, m)}^j \mathcal{A}_{k,2n-j} (-2)^{2n-j} \binom{n}{2n-j}
    \frac{1}{n!} \mathcal{B}_{nm}`
when `k ≤ j`, `2 ∣ j - k`, and `1 ≤ m ≤ j`, and `0` otherwise. -/
noncomputable def tBarCoeff (d k j m : ℕ) : ℝ :=
  if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
    ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
      cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
        ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
  else 0

/-- Unfolding equation for `tBarCoeff`. -/
theorem tBarCoeff_def (d k j m : ℕ) :
    tBarCoeff d k j m =
      if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
        ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
          cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
            ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
      else 0 := by
  rfl

/-- Vanishing of `tBarCoeff` when `j - k` is odd. -/
theorem tBarCoeff_of_odd_diff {d k j m : ℕ} (h : (j - k) % 2 ≠ 0) :
    tBarCoeff d k j m = 0 := by
  unfold tBarCoeff
  simp [h]

/-- Vanishing of `tBarCoeff` when `j < k`. -/
theorem tBarCoeff_of_gt {d k j m : ℕ} (h : j < k) :
    tBarCoeff d k j m = 0 := by
  unfold tBarCoeff
  simp [show ¬ k ≤ j by omega]

/-- Spherical-harmonic transfer coefficient `\mathcal{T}_{k,j,m}^{(\alpha)} =
Z_k^{(\alpha)} \overline{\mathcal{T}}_{k,j,m}^{(\alpha)}` (Section A.2, line 1068). -/
noncomputable def tCoeff (d k j m : ℕ) : ℝ :=
  additionNormConst d k * tBarCoeff d k j m

/-- Unfolding equation for `tCoeff`. -/
theorem tCoeff_def (d k j m : ℕ) :
    tCoeff d k j m = additionNormConst d k * tBarCoeff d k j m := by
  rfl

/-- Radial Gegenbauer coefficient `\overline{\mathcal{K}}^{(k)}_j(r', r)` for `j ≥ 0`,
including the `n = 0` (`k = 0, j = 0`) Taylor constant term `K(r)`. -/
noncomputable def radialGegenbauerTerm (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) : ℝ :=
  if j = 0 then (if k = 0 then K r else 0)
  else r' ^ j * ∑ m ∈ Finset.Icc 1 j,
    iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tBarCoeff d k j m

/-- Unfolding equation for `radialGegenbauerTerm`. -/
theorem radialGegenbauerTerm_def (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) :
    radialGegenbauerTerm K d k j r' r =
      if j = 0 then (if k = 0 then K r else 0)
      else r' ^ j * ∑ m ∈ Finset.Icc 1 j,
        iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tBarCoeff d k j m := by
  rfl

/-- Radial spherical-harmonic coefficient `\mathcal{K}^{(k)}_j(r', r)` for `j ≥ 0`
(Eq. (7) `\label{eq:kdef}`, restored at `(k, j) = (0, 0)` by including `K(r)`). -/
noncomputable def radialHarmonicTerm (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) : ℝ :=
  if j = 0 then (if k = 0 then K r else 0)
  else r' ^ j * ∑ m ∈ Finset.Icc 1 j,
    iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m

/-- Unfolding equation for `radialHarmonicTerm`. -/
theorem radialHarmonicTerm_def (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) :
    radialHarmonicTerm K d k j r' r =
      if j = 0 then (if k = 0 then K r else 0)
      else r' ^ j * ∑ m ∈ Finset.Icc 1 j,
        iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m := by
  rfl

/-- Literal Eq. (7) (`\label{eq:kdef}`) radial coefficient starting the inner sum at `m = 1`
(which omits `K(r)` at `j = 0`). -/
noncomputable def literalKdefTerm (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) : ℝ :=
  r' ^ j * ∑ m ∈ Finset.Icc 1 j,
    iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m

/-- Unfolding equation for `literalKdefTerm`. -/
theorem literalKdefTerm_def (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) :
    literalKdefTerm K d k j r' r =
      r' ^ j * ∑ m ∈ Finset.Icc 1 j,
        iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m := by
  rfl

/-- Vanishing of `radialHarmonicTerm` when `j < k`. -/
theorem radialHarmonicTerm_of_gt {K : ℝ → ℝ} {d k j : ℕ} (h : j < k) (r' r : ℝ) :
    radialHarmonicTerm K d k j r' r = 0 := by
  unfold radialHarmonicTerm tCoeff
  by_cases hj : j = 0
  · subst hj; simp [show k ≠ 0 by omega]
  · simp [hj, tBarCoeff_of_gt h]

/-- Vanishing of `radialGegenbauerTerm` when `j < k`. -/
theorem radialGegenbauerTerm_of_gt {K : ℝ → ℝ} {d k j : ℕ} (h : j < k) (r' r : ℝ) :
    radialGegenbauerTerm K d k j r' r = 0 := by
  unfold radialGegenbauerTerm
  by_cases hj : j = 0
  · subst hj; simp [show k ≠ 0 by omega]
  · simp [hj, tBarCoeff_of_gt h]

/-- Scaling relation `\mathcal{K}^{(k)}_j = Z_k^{(\alpha)} \overline{\mathcal{K}}^{(k)}_j`. -/
theorem radialHarmonicTerm_eq_additionNormConst_mul {K : ℝ → ℝ} {d : ℕ}
    (k j : ℕ) (r' r : ℝ) :
    radialHarmonicTerm K d k j r' r =
      additionNormConst d k * radialGegenbauerTerm K d k j r' r := by
  unfold radialHarmonicTerm radialGegenbauerTerm tCoeff
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk
      simp [additionNormConst_zero]
    · simp [hk]
  · simp only [hj, ↓reduceIte]
    rw [Finset.mul_sum (a := r' ^ j), Finset.mul_sum (a := r' ^ j),
      Finset.mul_sum (a := additionNormConst d k)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

/-- Truncated radial kernel `\mathcal{K}_p^{(k)}(r', r) = \sum_{j=k}^p \mathcal{K}^{(k)}_j(r', r)`
(Section 3.4 Eq. (8) `\label{eq:finaltrunc}`). -/
noncomputable def radialHarmonicPartial (K : ℝ → ℝ) (d p k : ℕ) (r' r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k p, radialHarmonicTerm K d k j r' r

/-- Unfolding equation for `radialHarmonicPartial`. -/
theorem radialHarmonicPartial_def (K : ℝ → ℝ) (d p k : ℕ) (r' r : ℝ) :
    radialHarmonicPartial K d p k r' r =
      ∑ j ∈ Finset.Icc k p, radialHarmonicTerm K d k j r' r := by
  rfl

/-- Truncated radial Gegenbauer kernel `\overline{\mathcal{K}}_p^{(k)}(r', r)`. -/
noncomputable def radialGegenbauerPartial (K : ℝ → ℝ) (d p k : ℕ) (r' r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k p, radialGegenbauerTerm K d k j r' r

/-- Unfolding equation for `radialGegenbauerPartial`. -/
theorem radialGegenbauerPartial_def (K : ℝ → ℝ) (d p k : ℕ) (r' r : ℝ) :
    radialGegenbauerPartial K d p k r' r =
      ∑ j ∈ Finset.Icc k p, radialGegenbauerTerm K d k j r' r := by
  rfl

/-- Value of `radialGegenbauerTerm` at `j = 0`. -/
@[simp]
theorem radialGegenbauerTerm_zero (K : ℝ → ℝ) (d k : ℕ) (r' r : ℝ) :
    radialGegenbauerTerm K d k 0 r' r = if k = 0 then K r else 0 := by
  rfl

/-- Vanishing of `radialGegenbauerTerm` when `r' = 0` and `j ≥ 1`. -/
theorem radialGegenbauerTerm_zero_left {K : ℝ → ℝ} {d k j : ℕ} (hj : 1 ≤ j) (r : ℝ) :
    radialGegenbauerTerm K d k j 0 r = 0 := by
  unfold radialGegenbauerTerm
  have hj0 : j ≠ 0 := by omega
  simp [hj0, zero_pow hj0]

/-- Value of `radialHarmonicTerm` at `j = 0`. -/
@[simp]
theorem radialHarmonicTerm_zero (K : ℝ → ℝ) (d k : ℕ) (r' r : ℝ) :
    radialHarmonicTerm K d k 0 r' r = if k = 0 then K r else 0 := by
  rfl

/-- Full radial kernel series `\mathcal{K}^{(k)}(r', r)`. -/
noncomputable def radialHarmonicSeries (K : ℝ → ℝ) (d k : ℕ) (r' r : ℝ) : ℝ :=
  ∑' n : ℕ, radialHarmonicTerm K d k (k + n) r' r

/-- Unfolding equation for `radialHarmonicSeries`. -/
theorem radialHarmonicSeries_def (K : ℝ → ℝ) (d k : ℕ) (r' r : ℝ) :
    radialHarmonicSeries K d k r' r =
      ∑' n : ℕ, radialHarmonicTerm K d k (k + n) r' r := by
  rfl

/-- Full radial Gegenbauer series `\overline{\mathcal{K}}^{(k)}(r', r)`. -/
noncomputable def radialGegenbauerSeries (K : ℝ → ℝ) (d k : ℕ) (r' r : ℝ) : ℝ :=
  ∑' n : ℕ, radialGegenbauerTerm K d k (k + n) r' r

/-- Unfolding equation for `radialGegenbauerSeries`. -/
theorem radialGegenbauerSeries_def (K : ℝ → ℝ) (d k : ℕ) (r' r : ℝ) :
    radialGegenbauerSeries K d k r' r =
      ∑' n : ℕ, radialGegenbauerTerm K d k (k + n) r' r := by
  rfl

end TransferCoefficients

section FiniteRearrangementAndConvergence

/-- **Absolute convergence majorant (Section A.2 Eqs. (26)–(27))**:
for `d ≥ 3`, `r' : ℝ`, `r > 0`, `x ∈ [-1, 1]`, and `n : ℕ`, the `(i, k)` Gegenbauer-binomial sum
is bounded by `((|r'| / r) * (|r'| / r + 2)) ^ n`. -/
theorem gegenbauer_binomial_abs_bound {d : ℕ} (hd : 3 ≤ d) {r' r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
      |cosChangeCoeff d k i * gegenbauerEval d k x *
        ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| ≤
      ((|r'| / r) * (|r'| / r + 2)) ^ n := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (i + 1),
        |cosChangeCoeff d k i * gegenbauerEval d k x *
          ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| ≤
      |(r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)| := by
    intro i _
    have hterm : ∀ k ∈ Finset.range (i + 1),
        |cosChangeCoeff d k i * gegenbauerEval d k x *
          ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| ≤
        |cosChangeCoeff d k i * gegenbauerEval d k 1| *
          |(r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)| := by
      intro k _
      rw [abs_mul (cosChangeCoeff d k i * gegenbauerEval d k x)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hge1 : |cosChangeCoeff d k i * gegenbauerEval d k x| ≤
          |cosChangeCoeff d k i * gegenbauerEval d k 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (cosChangeCoeff_nonneg hd k i)]
        refine mul_le_mul_of_nonneg_left ?_ (cosChangeCoeff_nonneg hd k i)
        have h1 : |gegenbauerEval d k 1| = ((k + d - 3).choose k : ℝ) := by
          rw [gegenbauerEval_one_eq_choose hd k]
          exact abs_of_nonneg (Nat.cast_nonneg _)
        rw [h1]
        exact abs_gegenbauerEval_le_choose hd k hx
      exact hge1
    calc
      ∑ k ∈ Finset.range (i + 1),
          |cosChangeCoeff d k i * gegenbauerEval d k x *
            ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))|
        ≤ ∑ k ∈ Finset.range (i + 1),
            |cosChangeCoeff d k i * gegenbauerEval d k 1| *
              |(r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)| :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range (i + 1), |cosChangeCoeff d k i * gegenbauerEval d k 1|) *
            |(r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)| := by
          rw [← Finset.sum_mul]
      _ = |(r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)| := by
          rw [sum_abs_cosChangeCoeff_mul_gegenbauerEval_one hd i, one_mul]
  calc
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        |cosChangeCoeff d k i * gegenbauerEval d k x *
          ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))|
      ≤ ∑ i ∈ Finset.range (n + 1),
          |(r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)| :=
        Finset.sum_le_sum h1
    _ = ∑ i ∈ Finset.range (n + 1),
          (((|r'| / r) ^ 2) ^ (n - i) * (2 * (|r'| / r)) ^ i * (n.choose i : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_div, abs_of_pos hr, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos hr,
          Nat.abs_cast, pow_mul]
    _ = (2 * (|r'| / r) + (|r'| / r) ^ 2) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ((|r'| / r) * (|r'| / r + 2)) ^ n := by
        ring

/-- Atomic term of the Taylor triple sum over `(n, i, k)`. -/
noncomputable def taylorTripleAtom (K : ℝ → ℝ) (d : ℕ) (r' r x : ℝ) (n i k : ℕ) : ℝ :=
  if 1 ≤ n ∧ i ≤ n ∧ k ≤ i then
    gegenbauerEval d k x *
      (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
        r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ)) *
        ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)
  else 0

theorem taylorTripleAtom_def (K : ℝ → ℝ) (d : ℕ) (r' r x : ℝ) (n i k : ℕ) :
    taylorTripleAtom K d r' r x n i k =
      if 1 ≤ n ∧ i ≤ n ∧ k ≤ i then
        gegenbauerEval d k x *
          (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
            r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ)) *
            ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)
      else 0 := by
  rfl

theorem taylorTripleAtom_of_not {K : ℝ → ℝ} {d : ℕ} {r' r x : ℝ} {n i k : ℕ}
    (h : ¬ (1 ≤ n ∧ i ≤ n ∧ k ≤ i)) :
    taylorTripleAtom K d r' r x n i k = 0 := by
  unfold taylorTripleAtom
  exact ite_eq_right h

@[simp]
theorem taylorTripleAtom_zero (K : ℝ → ℝ) (d : ℕ) (r' r x : ℝ) (i k : ℕ) :
    taylorTripleAtom K d r' r x 0 i k = 0 :=
  taylorTripleAtom_of_not (by omega)

/-- Atomic term of the reindexed Gegenbauer triple sum over `(k, j, n)`. -/
noncomputable def reindexedAtom (K : ℝ → ℝ) (d : ℕ) (r' r x : ℝ) (k j n : ℕ) : ℝ :=
  if 1 ≤ j ∧ k ≤ j ∧ (j - k) % 2 = 0 ∧ (j + k) / 2 ≤ n ∧ n ≤ j then
    gegenbauerEval d k x *
      (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
        ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) *
        r' ^ j * r ^ (-(j : ℤ)) *
        ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)
  else 0

theorem reindexedAtom_def (K : ℝ → ℝ) (d : ℕ) (r' r x : ℝ) (k j n : ℕ) :
    reindexedAtom K d r' r x k j n =
      if 1 ≤ j ∧ k ≤ j ∧ (j - k) % 2 = 0 ∧ (j + k) / 2 ≤ n ∧ n ≤ j then
        gegenbauerEval d k x *
          (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
            ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) *
            r' ^ j * r ^ (-(j : ℤ)) *
            ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)
      else 0 := by
  rfl

theorem reindexedAtom_of_not {K : ℝ → ℝ} {d : ℕ} {r' r x : ℝ} {k j n : ℕ}
    (h : ¬ (1 ≤ j ∧ k ≤ j ∧ (j - k) % 2 = 0 ∧ (j + k) / 2 ≤ n ∧ n ≤ j)) :
    reindexedAtom K d r' r x k j n = 0 := by
  unfold reindexedAtom
  exact ite_eq_right h

@[simp]
theorem reindexedAtom_zero_j (K : ℝ → ℝ) (d : ℕ) (r' r x : ℝ) (k n : ℕ) :
    reindexedAtom K d r' r x k 0 n = 0 :=
  reindexedAtom_of_not (by omega)

theorem taylorTripleAtom_eq_zero_of_odd {K : ℝ → ℝ} {d : ℕ} {r' r x : ℝ}
    {n i k : ℕ} (h : (i - k) % 2 ≠ 0) :
    taylorTripleAtom K d r' r x n i k = 0 := by
  unfold taylorTripleAtom
  split_ifs with hp
  · rw [cosChangeCoeff_of_not (by omega)]
    simp
  · rfl

theorem taylor_nth_eq_sum_triple {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    {r' r x : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (hK : ContDiffOn ℝ n K {y | y ≠ 0}) :
    (epsOfAngle r' r x) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        taylorTripleAtom K d r' r x n i k := by
  rw [iteratedDeriv_comp_mul_sqrt_one_add_zero hr.ne' hn hK]
  have heps : (epsOfAngle r' r x) ^ n =
      ∑ i ∈ Finset.range (n + 1),
        (-2 * (r' / r) * x) ^ i * ((r' / r) ^ 2) ^ (n - i) * (n.choose i : ℝ) := by
    unfold epsOfAngle
    rw [show (r' / r) * (r' / r - 2 * x) = -2 * (r' / r) * x + (r' / r) ^ 2 by ring, add_pow]
  rw [heps, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hxi : (-2 * (r' / r) * x) ^ i = (-2 : ℝ) ^ i * (r' / r) ^ i * x ^ i := by
    rw [mul_pow, mul_pow]
  have hfactor :
      ((-2 * (r' / r) * x) ^ i * ((r' / r) ^ 2) ^ (n - i) * (n.choose i : ℝ)) /
          (n.factorial : ℝ) *
        (∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m) =
      (∑ k ∈ Finset.range (i + 1), cosChangeCoeff d k i * gegenbauerEval d k x) *
        ((-2 : ℝ) ^ i * (r' / r) ^ i * ((r' / r) ^ 2) ^ (n - i) *
          ((n.choose i : ℝ) / (n.factorial : ℝ)) *
          ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m) := by
    rw [hxi, pow_eq_sum_cosChangeCoeff_mul_gegenbauerEval hd i x]
    ring
  rw [hfactor, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold taylorTripleAtom
  simp only [hn, hi_le, hk_le, and_self, ↓reduceIte]
  have hpow_r' : (r' / r) ^ i * ((r' / r) ^ 2) ^ (n - i) =
      r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ)) := by
    rw [← pow_mul, ← pow_add, show i + 2 * (n - i) = 2 * n - i by omega,
      div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  calc
    cosChangeCoeff d k i * gegenbauerEval d k x *
        ((-2 : ℝ) ^ i * (r' / r) ^ i * ((r' / r) ^ 2) ^ (n - i) *
          ((n.choose i : ℝ) / (n.factorial : ℝ)) *
          ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)
      = gegenbauerEval d k x *
          (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
            ((r' / r) ^ i * ((r' / r) ^ 2) ^ (n - i)) *
            ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m) := by
        ring
    _ = gegenbauerEval d k x *
          (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
            r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ)) *
            ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m) := by
        rw [hpow_r']; ring

theorem sum_abs_taylorTripleAtom_le {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    {r' r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    (hK : ContDiffOn ℝ n K {y | y ≠ 0}) :
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        |taylorTripleAtom K d r' r x n i k| ≤
      |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        ((|r'| / r) * (|r'| / r + 2)) ^ n := by
  have hderiv := (iteratedDeriv_comp_mul_sqrt_one_add_zero hr.ne' hn hK).symm
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (i + 1),
      |taylorTripleAtom K d r' r x n i k| =
      |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
        |cosChangeCoeff d k i * gegenbauerEval d k x *
          ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| := by
    intro i hi k hk
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold taylorTripleAtom
    simp only [hn, hi_le, hk_le, and_self, ↓reduceIte]
    have hpow : r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ)) =
        (r' / r) ^ (2 * (n - i)) * (r' / r) ^ i := by
      rw [zpow_neg, zpow_natCast, div_pow, div_pow, ← div_eq_mul_inv,
        ← show 2 * (n - i) + i = 2 * n - i by omega, pow_add, pow_add]
      ring
    calc
      |gegenbauerEval d k x *
          (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
            r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ)) *
            ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)|
        = |gegenbauerEval d k x *
            (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
              (r' ^ (2 * n - i) * r ^ (-((2 * n - i : ℕ) : ℤ))) *
              iteratedDeriv n (fun ε ↦ K (r * Real.sqrt (1 + ε))) 0)| := by
          rw [hderiv]; ring_nf
      _ = |gegenbauerEval d k x *
            (cosChangeCoeff d k i * (-2 : ℝ) ^ i * ((n.choose i : ℝ) / (n.factorial : ℝ)) *
              ((r' / r) ^ (2 * (n - i)) * (r' / r) ^ i) *
              iteratedDeriv n (fun ε ↦ K (r * Real.sqrt (1 + ε))) 0)| := by
          rw [hpow]
      _ = |(iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)) *
            (cosChangeCoeff d k i * gegenbauerEval d k x *
              ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ)))| := by
          rw [mul_pow]; ring_nf
      _ = |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
            |cosChangeCoeff d k i * gegenbauerEval d k x *
              ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| := abs_mul _ _
  calc
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        |taylorTripleAtom K d r' r x n i k|
      = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
          |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
            |cosChangeCoeff d k i * gegenbauerEval d k x *
              ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ hterm i hi k hk
    _ = |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
          ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
            |cosChangeCoeff d k i * gegenbauerEval d k x *
              ((r' / r) ^ (2 * (n - i)) * (-2 * (r' / r)) ^ i * (n.choose i : ℝ))| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ |iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ)| *
          ((|r'| / r) * (|r'| / r + 2)) ^ n := by
        gcongr
        exact gegenbauer_binomial_abs_bound hd hr hx n

theorem sum_n_reindexedAtom_eq {K : ℝ → ℝ} {d : ℕ} {r' r x : ℝ}
    {k j : ℕ} (hj : 1 ≤ j) (hr_ne : r ≠ 0) :
    ∑ n ∈ Finset.Icc 1 j, reindexedAtom K d r' r x k j n =
      gegenbauerEval d k x * radialGegenbauerTerm K d k j r' r := by
  by_cases hcond : k ≤ j ∧ (j - k) % 2 = 0
  · have hr_pow : ∀ m : ℕ, r ^ (-(j : ℤ)) * r ^ m = r ^ ((m : ℤ) - (j : ℤ)) := by
      intro m
      rw [← zpow_natCast r m, ← zpow_add₀ hr_ne, add_comm]
      rfl
    have hsplit_n :
        ∑ n ∈ Finset.Icc 1 j, reindexedAtom K d r' r x k j n =
        ∑ n ∈ Finset.Icc (max 1 ((j + k) / 2)) j,
          gegenbauerEval d k x *
            (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
              ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) *
              r' ^ j * r ^ (-(j : ℤ)) *
              ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m) := by
      have hfil : (Finset.Icc 1 j).filter (fun n ↦ (j + k) / 2 ≤ n) =
          Finset.Icc (max 1 ((j + k) / 2)) j := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hterm : ∀ n ∈ Finset.Icc 1 j,
          reindexedAtom K d r' r x k j n =
            if (j + k) / 2 ≤ n then
              gegenbauerEval d k x *
                (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                  ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) *
                  r' ^ j * r ^ (-(j : ℤ)) *
                  ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m)
            else 0 := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        unfold reindexedAtom
        split_ifs with h1 h2 h3
        · rfl
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfil]
    rw [hsplit_n]
    have hjk1 : 1 ≤ (j + k) / 2 := by omega
    rw [show max 1 ((j + k) / 2) = (j + k) / 2 by omega]
    have hswap :
        ∑ n ∈ Finset.Icc ((j + k) / 2) j,
          gegenbauerEval d k x *
            (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
              ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) *
              r' ^ j * r ^ (-(j : ℤ)) *
              ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m) =
        ∑ n ∈ Finset.Icc ((j + k) / 2) j, ∑ m ∈ Finset.Icc 1 j,
          if m ≤ n then
            gegenbauerEval d k x * (r' ^ j *
              (iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                  ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m)))
          else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [← Finset.sum_filter]
      have hfil : (Finset.Icc 1 j).filter (fun m ↦ m ≤ n) = Finset.Icc 1 n := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfil, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← hr_pow m]
      ring
    rw [hswap, Finset.sum_comm]
    unfold radialGegenbauerTerm tBarCoeff
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    have hpull :
        gegenbauerEval d k x * (r' ^ j * ∑ m ∈ Finset.Icc 1 j, iteratedDeriv m K r *
          r ^ ((m : ℤ) - (j : ℤ)) *
          if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
            ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
              cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
          else 0) =
        ∑ m ∈ Finset.Icc 1 j, gegenbauerEval d k x * (r' ^ j *
          (iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
            if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
              ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
                cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                  ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
            else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hpull]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp only [hcond.1, hcond.2, hm.1, hm.2, and_self, ↓reduceIte]
    rw [← Finset.sum_filter]
    have hfil : (Finset.Icc ((j + k) / 2) j).filter (fun n ↦ m ≤ n) =
        Finset.Icc (max ((j + k) / 2) m) j := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  · have hzero_n : ∀ n ∈ Finset.Icc 1 j, reindexedAtom K d r' r x k j n = 0 := by
      intro n _
      unfold reindexedAtom
      exact ite_eq_right (by omega)
    rw [Finset.sum_eq_zero hzero_n]
    unfold radialGegenbauerTerm tBarCoeff
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    have hzero_m :
        ∑ m ∈ Finset.Icc 1 j, iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
          (if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
            ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
              cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [show (if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
          ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
            cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
              ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
        else 0) = 0 from ite_eq_right (by omega), mul_zero]
    rw [hzero_m, mul_zero, mul_zero]

/-- **Finite-order Taylor-to-Gegenbauer rearrangement (Section A.2 Eqs. (22)–(29))**:
for `N : ℕ`, `d ≥ 3`, `r > 0`, `r' x : ℝ`, and `K` `N`-times continuously differentiable on
`{y | y ≠ 0}`, the `N`-th Taylor partial sum of `K(r √(1 + ε))` at `ε = 0` equals the
rearranged Gegenbauer radial expansion. -/
theorem taylor_partial_eq_gegenbauer_rearranged {K : ℝ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    {r' r x : ℝ} (hr : 0 < r) (N : ℕ) (hK : ContDiffOn ℝ N K {y | y ≠ 0}) :
    (∑ n ∈ Finset.range (N + 1),
      (epsOfAngle r' r x) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0) =
    K r + ∑ k ∈ Finset.range (2 * N + 1), gegenbauerEval d k x *
      ∑ j ∈ Finset.Icc (max 1 k) (2 * N),
        if (j - k) % 2 = 0 then
          r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
            iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
              ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                  ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
        else 0 := by
  have hr_ne : r ≠ 0 := hr.ne'
  rw [Finset.sum_range_succ' _ N]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iteratedDeriv_zero]
  rw [show (1 : ℝ) + 0 = 1 by ring, Real.sqrt_one, mul_one, add_comm]
  congr 1
  have hstep1 :
      (∑ q ∈ Finset.range N,
        (epsOfAngle r' r x) ^ (q + 1) / ((q + 1).factorial : ℝ) *
          iteratedDeriv (q + 1) (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0) =
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        taylorTripleAtom K d r' r x n i k := by
    have hIcc : Finset.Icc 1 N = (Finset.range N).image (fun q ↦ q + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hn; exact ⟨n - 1, by omega, by omega⟩
      · rintro ⟨q, hq, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_lt : q < N := Finset.mem_range.mp hq
    have hK_le : ContDiffOn ℝ (q + 1) K {y | y ≠ 0} :=
      hK.of_le (by exact_mod_cast (show q + 1 ≤ N by omega))
    exact taylor_nth_eq_sum_triple hd hr (by omega) hK_le
  rw [hstep1]
  have hlhs_embed :
      (∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
        taylorTripleAtom K d r' r x n i k) =
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        taylorTripleAtom K d r' r x n i k := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hi_sub :
        (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (i + 1),
          taylorTripleAtom K d r' r x n i k) =
        ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (i + 1),
          taylorTripleAtom K d r' r x n i k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi_not ↦ ?_
      rw [Finset.mem_range] at hi_not
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      unfold taylorTripleAtom
      exact ite_eq_right (by omega)
    rw [hi_sub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hin : i ≤ n
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
      rw [Finset.mem_range] at hk_not
      unfold taylorTripleAtom
      exact ite_eq_right (by omega)
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;>
      · intro k _; unfold taylorTripleAtom; exact ite_eq_right (by omega)
  have hrhs_embed :
      (∑ k ∈ Finset.range (2 * N + 1), gegenbauerEval d k x *
        ∑ j ∈ Finset.Icc (max 1 k) (2 * N),
          if (j - k) % 2 = 0 then
            r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
              iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                  cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                    ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
          else 0) =
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc 1 (2 * N), ∑ n ∈ Finset.Icc 1 N,
        reindexedAtom K d r' r x k j n := by
    have hsplit_k :
        (∑ k ∈ Finset.range (2 * N + 1), gegenbauerEval d k x *
          ∑ j ∈ Finset.Icc (max 1 k) (2 * N),
            if (j - k) % 2 = 0 then
              r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
                iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
            else 0) =
        ∑ k ∈ Finset.range (N + 1), gegenbauerEval d k x *
          ∑ j ∈ Finset.Icc (max 1 k) (2 * N),
            if (j - k) % 2 = 0 then
              r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
                iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
            else 0 := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hk_not ↦ ?_).symm
      rw [Finset.mem_range] at hk hk_not
      have hk_gt : N < k := by omega
      have hzero_j :
          ∑ j ∈ Finset.Icc (max 1 k) (2 * N),
            (if (j - k) % 2 = 0 then
              r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
                iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        split_ifs with hpar
        · have hzero_m :
              ∑ m ∈ Finset.Icc 1 (min j N),
                iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m = 0 := by
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            have hzero_n :
                ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                  cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                    ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m = 0 := by
              refine Finset.sum_eq_zero fun n hn ↦ ?_
              rw [Finset.mem_Icc] at hn
              have h2nk : 2 * n - j < k := by omega
              rw [cosChangeCoeff_of_not (by omega)]
              simp
            rw [hzero_n, mul_zero]
          rw [hzero_m, mul_zero]
        · rfl
      rw [hzero_j, mul_zero]
    rw [hsplit_k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_j :
        (gegenbauerEval d k x *
          ∑ j ∈ Finset.Icc (max 1 k) (2 * N),
            if (j - k) % 2 = 0 then
              r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
                iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
            else 0) =
        ∑ j ∈ Finset.Icc 1 (2 * N),
          gegenbauerEval d k x *
            (if k ≤ j ∧ (j - k) % 2 = 0 then
              r' ^ j * ∑ m ∈ Finset.Icc 1 (min j N),
                iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m
            else 0) := by
      have hfil : Finset.Icc (max 1 k) (2 * N) = (Finset.Icc 1 (2 * N)).filter (fun j ↦ k ≤ j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfil, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : k ≤ j <;> by_cases hpar : (j - k) % 2 = 0 <;> simp [hkj, hpar]
    rw [hsub_j]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    by_cases hkj_par : k ≤ j ∧ (j - k) % 2 = 0
    · simp only [hkj_par, and_self, ↓reduceIte]
      have hswap :
          gegenbauerEval d k x * (r' ^ j *
            ∑ m ∈ Finset.Icc 1 (min j N),
              iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                  cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                    ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            if (j + k) / 2 ≤ n ∧ n ≤ j ∧ m ≤ n then
              gegenbauerEval d k x * (r' ^ j *
                (iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                    ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m)))
            else 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsub_m :
            ∑ m ∈ Finset.Icc 1 (min j N),
              gegenbauerEval d k x * (r' ^ j *
                (iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                    cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                      ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m)) =
            ∑ m ∈ Finset.Icc 1 N,
              if m ≤ j then
                gegenbauerEval d k x * (r' ^ j *
                  (iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                    ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) (min j N),
                      cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                        ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m))
              else 0 := by
          rw [← Finset.sum_filter]
          have hfil : (Finset.Icc 1 N).filter (fun m ↦ m ≤ j) = Finset.Icc 1 (min j N) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfil]
        rw [hsub_m]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        by_cases hmj : m ≤ j
        · simp only [hmj, ↓reduceIte]
          rw [← Finset.sum_filter]
          have hfil : (Finset.Icc 1 N).filter (fun n ↦ (j + k) / 2 ≤ n ∧ n ≤ j ∧ m ≤ n) =
              Finset.Icc (max ((j + k) / 2) m) (min j N) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfil, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        · simp only [hmj, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro n _; exact ite_eq_right (by omega)
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      by_cases hnj : (j + k) / 2 ≤ n ∧ n ≤ j
      · have hfil : (Finset.Icc 1 N).filter (fun m ↦ (j + k) / 2 ≤ n ∧ n ≤ j ∧ m ≤ n) =
            Finset.Icc 1 n := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.sum_filter, hfil]
        unfold reindexedAtom
        simp only [hj.1, hkj_par.1, hkj_par.2, hnj.1, hnj.2, and_self, ↓reduceIte]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hz : r ^ ((m : ℤ) - (j : ℤ)) = r ^ (-(j : ℤ)) * r ^ m := by
          rw [← zpow_natCast r m, ← zpow_add₀ hr_ne, add_comm]
          rfl
        rw [hz]
        ring
      · have h0 : ∀ m ∈ Finset.Icc 1 N,
            (if (j + k) / 2 ≤ n ∧ n ≤ j ∧ m ≤ n then
              gegenbauerEval d k x * (r' ^ j *
                (iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) *
                  (cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
                    ((n.choose (2 * n - j) : ℝ) / (n.factorial : ℝ)) * bellSqrtCoeff n m)))
            else 0) = 0 := by
          intro m _; exact ite_eq_right (by omega)
        rw [Finset.sum_eq_zero h0]
        unfold reindexedAtom
        exact (ite_eq_right (by omega)).symm
    · simp only [hkj_par, ↓reduceIte, mul_zero]
      refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
      unfold reindexedAtom
      exact ite_eq_right (by omega)
  rw [hlhs_embed, hrhs_embed]
  let S₁ : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)))).filter
      (fun p ↦ p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.2.1 ∧ (p.2.1 - p.2.2) % 2 = 0)
  let S₂ : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range (N + 1)) ×ˢ ((Finset.Icc 1 (2 * N)) ×ˢ (Finset.Icc 1 N))).filter
      (fun q ↦ q.1 ≤ q.2.1 ∧ (q.2.1 - q.1) % 2 = 0 ∧
        (q.2.1 + q.1) / 2 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1)
  have hL_fil :
      (∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        taylorTripleAtom K d r' r x n i k) =
      ∑ p ∈ S₁, taylorTripleAtom K d r' r x p.1 p.2.1 p.2.2 := by
    have hprod :
        (∑ n ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          taylorTripleAtom K d r' r x n i k) =
        ∑ p ∈ (Finset.Icc 1 N) ×ˢ ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))),
          taylorTripleAtom K d r' r x p.1 p.2.1 p.2.2 := by
      rw [Finset.sum_product' (f := fun n (ik : ℕ × ℕ) ↦ taylorTripleAtom K d r' r x n ik.1 ik.2)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_product']
    rw [hprod]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    rintro ⟨n, i, k⟩ hp hp_not
    simp only [Finset.mem_filter, hp, true_and, not_and] at hp_not
    unfold taylorTripleAtom
    by_cases hn1 : 1 ≤ n ∧ i ≤ n ∧ k ≤ i
    · have hodd : (i - k) % 2 ≠ 0 := hp_not hn1.2.1 hn1.2.2
      have hc : cosChangeCoeff d k i = 0 :=
        cosChangeCoeff_of_not (show ¬ (k ≤ i ∧ (i - k) % 2 = 0) by omega)
      simp only [hn1.1, hn1.2.1, hn1.2.2, and_self, ↓reduceIte, hc, zero_mul, mul_zero]
    · simp [hn1]
  have hR_fil :
      (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc 1 (2 * N), ∑ n ∈ Finset.Icc 1 N,
        reindexedAtom K d r' r x k j n) =
      ∑ q ∈ S₂, reindexedAtom K d r' r x q.1 q.2.1 q.2.2 := by
    have hprod :
        (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc 1 (2 * N), ∑ n ∈ Finset.Icc 1 N,
          reindexedAtom K d r' r x k j n) =
        ∑ q ∈ (Finset.range (N + 1)) ×ˢ ((Finset.Icc 1 (2 * N)) ×ˢ (Finset.Icc 1 N)),
          reindexedAtom K d r' r x q.1 q.2.1 q.2.2 := by
      rw [Finset.sum_product' (f := fun k (jn : ℕ × ℕ) ↦ reindexedAtom K d r' r x k jn.1 jn.2)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_product']
    rw [hprod]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    rintro ⟨k, j, n⟩ hq hq_not
    simp only [Finset.mem_filter] at hq_not
    unfold reindexedAtom
    exact ite_eq_right (fun hc ↦ hq_not ⟨hq, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
  rw [hL_fil, hR_fil]
  refine Finset.sum_bij' (fun p _ ↦ (p.2.2, 2 * p.1 - p.2.1, p.1))
    (fun q _ ↦ (q.2.2, 2 * q.2.2 - q.2.1, q.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, i, k⟩ hp
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hp ⊢
    have h2 : 2 ∣ i - k := Nat.dvd_of_mod_eq_zero hp.2.2.2
    obtain ⟨t, ht⟩ := h2
    have hik : i = k + 2 * t := by omega
    refine ⟨⟨by omega, ⟨by omega, by omega⟩, ⟨hp.1.1.1, hp.1.1.2⟩⟩, by omega, ?_, by omega,
      by omega⟩
    rw [show 2 * n - i - k = 2 * (n - k - t) by omega]
    omega
  · rintro ⟨k, j, n⟩ hq
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hq ⊢
    have hk_le_j : k ≤ j := hq.2.1
    have h2 : 2 ∣ j - k := Nat.dvd_of_mod_eq_zero hq.2.2.1
    obtain ⟨t, ht⟩ := h2
    have hjk : j = k + 2 * t := by omega
    have hjk_le_n : (j + k) / 2 ≤ n := hq.2.2.2.1
    have hn_le_j : n ≤ j := hq.2.2.2.2
    have hn_ge : k + t ≤ n := by omega
    refine ⟨⟨⟨hq.1.2.2.1, hq.1.2.2.2⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, ?_⟩
    rw [show 2 * n - j - k = 2 * (n - k - t) by omega]
    omega
  · rintro ⟨n, i, k⟩ hp
    simp only [S₁, Finset.mem_filter] at hp
    ext <;> dsimp; omega
  · rintro ⟨k, j, n⟩ hq
    simp only [S₂, Finset.mem_filter] at hq
    ext <;> dsimp; omega
  · rintro ⟨n, i, k⟩ hp
    simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    unfold taylorTripleAtom reindexedAtom
    have h1 : 1 ≤ n ∧ i ≤ n ∧ k ≤ i := ⟨hp.1.1.1, hp.2.1, hp.2.2.1⟩
    have h2 : 1 ≤ 2 * n - i ∧ k ≤ 2 * n - i ∧ (2 * n - i - k) % 2 = 0 ∧
        (2 * n - i + k) / 2 ≤ n ∧ n ≤ 2 * n - i := by omega
    simp only [h1.1, h1.2.1, h1.2.2, and_self, ↓reduceIte, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
      h2.2.2.2.2, show 2 * n - (2 * n - i) = i by omega]

end FiniteRearrangementAndConvergence

end Papers.arxiv_2106_04487
