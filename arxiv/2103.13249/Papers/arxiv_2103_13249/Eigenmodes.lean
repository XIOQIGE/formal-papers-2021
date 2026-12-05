module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Hassler and Mehdi Hosseinkouchack,
   "New Proofs of the Basel Problem using Stochastic Processes", arXiv:2103.13249 (v1),
   https://arxiv.org/abs/2103.13249. Original paper copyright (c) 2021 Uwe Hassler and
   Mehdi Hosseinkouchack, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

/-!
# Eigenmodes, Bessel Roots of Order `3 / 2`, and Fredholm Calculus on `[0, 1]`

Formalization of the explicit eigenvalues, normalization constants, and eigenfunctions for the
standard Wiener process, demeaned Wiener process, detrended Wiener process, and Brownian bridge on
`[0, 1]`, together with the positive roots of the spherical Bessel function `J_{3/2}`, `L²([0, 1])`
orthonormality, trend orthogonality, `min(s, t)` integral calculus, and harmonic ODE uniqueness
(`Basel13.tex`, Section 4, lines 164–178, and Section 5, lines 199–200) from Uwe Hassler and Mehdi
Hosseinkouchack, *New Proofs of the Basel Problem using Stochastic Processes*
(`arXiv:2103.13249v1`).

All results in this module are proved without importing any pre-existing evaluation of `ζ(2)`.

## Main declarations

* **`ℕ+` parity splittings**:
* `Papers.arxiv_2103_13249.oddPNat`, `Papers.arxiv_2103_13249.evenPNat`,
    `Papers.arxiv_2103_13249.pnatOddEvenEquiv`:
    odd/even embeddings `n ↦ 2n - 1` and `n ↦ 2n` on `ℕ+` and their sum equivalence
    `ℕ+ ⊕ ℕ+ ≃ ℕ+`.
* **Spherical Bessel function `J_{3/2}` and positive roots `z_{3/2, n}`**:
  * `Papers.arxiv_2103_13249.besselJ_three_halves_eq`,
    `Papers.arxiv_2103_13249.besselJ_three_halves_eq_zero_iff`,
    `Papers.arxiv_2103_13249.cos_ne_zero_of_sin_eq_mul_cos`,
    `Papers.arxiv_2103_13249.sin_ne_zero_of_sin_eq_mul_cos`: closed form
    `J_{3/2}(x) = √(2 / (π x)) (sin x / x - cos x)` and root characterization `sin x = x cos x`.
  * `Papers.arxiv_2103_13249.besselRoot32`, `Papers.arxiv_2103_13249.besselRoot32_pos`,
`Papers.arxiv_2103_13249.strictMono_besselRoot32`,
    `Papers.arxiv_2103_13249.besselJ_besselRoot32`,
`Papers.arxiv_2103_13249.sin_besselRoot32_eq`,
    `Papers.arxiv_2103_13249.cos_besselRoot32_ne_zero`,
    `Papers.arxiv_2103_13249.sin_besselRoot32_ne_zero`,
    `Papers.arxiv_2103_13249.besselJ_three_halves_eq_zero_iff_exists_besselRoot32`,
    `Papers.arxiv_2103_13249.sin_eq_mul_cos_iff_exists_besselRoot32`: positive roots `z_{3/2, n}`
    indexed by `ℕ+`.
* **Eigenvalues, normalization factor `Λ_j`, and eigenfunctions (`j : ℕ+`)**:
  * `Papers.arxiv_2103_13249.wienerEigenvalue`, `Papers.arxiv_2103_13249.demeanedEigenvalue`,
    `Papers.arxiv_2103_13249.detrendedEigenvalue`, `Papers.arxiv_2103_13249.bridgeEigenvalue`,
    `Papers.arxiv_2103_13249.detrendedNormFactor`.
  * `Papers.arxiv_2103_13249.wienerEigenfun`, `Papers.arxiv_2103_13249.wienerEigenfunMap`,
    `Papers.arxiv_2103_13249.demeanedEigenfun`, `Papers.arxiv_2103_13249.demeanedEigenfunMap`,
    `Papers.arxiv_2103_13249.detrendedEigenfun`, `Papers.arxiv_2103_13249.detrendedEigenfunMap`,
`Papers.arxiv_2103_13249.bridgeEigenfun`, `Papers.arxiv_2103_13249.bridgeEigenfunMap`, and
    special-point
    evaluations at `t = 1` and `t = 1 / 2`.
* **`L²([0, 1])` orthonormality and trend orthogonality**:
  * `Papers.arxiv_2103_13249.orthonormal_wienerEigenfunMap`,
    `Papers.arxiv_2103_13249.orthonormal_demeanedEigenfunMap`,
    `Papers.arxiv_2103_13249.orthonormal_detrendedEigenfunMap`,
    `Papers.arxiv_2103_13249.orthonormal_bridgeEigenfunMap`,
    `Papers.arxiv_2103_13249.integral_demeanedEigenfun`,
    `Papers.arxiv_2103_13249.integral_detrendedEigenfun`,
    `Papers.arxiv_2103_13249.integral_mul_detrendedEigenfun`.
* **`min(s, t)` integral operator calculus, mode identities, and harmonic ODE uniqueness**:
  * `Papers.arxiv_2103_13249.minIntegral`, `Papers.arxiv_2103_13249.minIntegral_eq_add`,
    `Papers.arxiv_2103_13249.hasDerivWithinAt_integral_to_one`,
    `Papers.arxiv_2103_13249.hasDerivWithinAt_minIntegral`,
`Papers.arxiv_2103_13249.integral_minIntegral`,
    `Papers.arxiv_2103_13249.integral_mul_minIntegral`.
  * `Papers.arxiv_2103_13249.minIntegral_wienerEigenfun`,
    `Papers.arxiv_2103_13249.minIntegral_demeanedEigenfun`,
    `Papers.arxiv_2103_13249.minIntegral_detrendedEigenfun_oddPNat`,
    `Papers.arxiv_2103_13249.minIntegral_detrendedEigenfun_evenPNat`,
    `Papers.arxiv_2103_13249.exists_affine_minIntegral_detrendedEigenfun`,
    `Papers.arxiv_2103_13249.minIntegral_bridgeEigenfun`,
    `Papers.arxiv_2103_13249.eq_cos_add_sin_of_hasDerivWithinAt_Icc`.

## Source correspondence

* Section 4 Lemma (`Basel13.tex`, lines 164–178): `Papers.arxiv_2103_13249.besselRoot32`,
  `Papers.arxiv_2103_13249.wienerEigenvalue`, `Papers.arxiv_2103_13249.demeanedEigenvalue`,
  `Papers.arxiv_2103_13249.detrendedEigenvalue`, `Papers.arxiv_2103_13249.detrendedNormFactor`,
  `Papers.arxiv_2103_13249.wienerEigenfun`, `Papers.arxiv_2103_13249.demeanedEigenfun`,
`Papers.arxiv_2103_13249.detrendedEigenfun`,
  `Papers.arxiv_2103_13249.orthonormal_wienerEigenfunMap`,
  `Papers.arxiv_2103_13249.orthonormal_demeanedEigenfunMap`,
  `Papers.arxiv_2103_13249.orthonormal_detrendedEigenfunMap`.
* Section 5 (`Basel13.tex`, lines 199–200, Brownian bridge eigenmodes):
  `Papers.arxiv_2103_13249.bridgeEigenvalue`, `Papers.arxiv_2103_13249.bridgeEigenfun`,
  `Papers.arxiv_2103_13249.orthonormal_bridgeEigenfunMap`,
  `Papers.arxiv_2103_13249.minIntegral_bridgeEigenfun`.

## Formalization Notes

In the display for $f_j^\tau(t)$ and the inline formula for $\Lambda_j$ (`Basel13.tex`, lines 175
and 177), $\lambda_j$ is written without the superscript $\tau$ where the detrended eigenvalue
$\lambda_j^\tau$ is intended; `Papers.arxiv_2103_13249.detrendedNormFactor` and
`Papers.arxiv_2103_13249.detrendedEigenfun` use `Papers.arxiv_2103_13249.detrendedEigenvalue`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13249

open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace

/-! ### `ℕ+` parity embeddings and equivalence `ℕ+ ⊕ ℕ+ ≃ ℕ+` -/

section ParityPNat

/-- The `n`-th odd positive natural number `2n - 1` in `ℕ+`. -/
def oddPNat (n : ℕ+) : ℕ+ := ⟨2 * (n : ℕ) - 1, by have := n.pos; omega⟩

/-- Definitional unfolding of `oddPNat`. -/
theorem oddPNat_def (n : ℕ+) : oddPNat n = ⟨2 * (n : ℕ) - 1, by have := n.pos; omega⟩ := by rfl

/-- The `n`-th even positive natural number `2n` in `ℕ+`. -/
def evenPNat (n : ℕ+) : ℕ+ := ⟨2 * (n : ℕ), by positivity⟩

/-- Definitional unfolding of `evenPNat`. -/
theorem evenPNat_def (n : ℕ+) : evenPNat n = ⟨2 * (n : ℕ), by positivity⟩ := by rfl

@[simp, grind =]
theorem coe_oddPNat (n : ℕ+) : ((oddPNat n : ℕ+) : ℕ) = 2 * (n : ℕ) - 1 := by rfl

@[simp, grind =]
theorem coe_evenPNat (n : ℕ+) : ((evenPNat n : ℕ+) : ℕ) = 2 * (n : ℕ) := by rfl

/-- Real cast formula `((oddPNat n : ℕ+) : ℝ) = 2 * (n : ℝ) - 1`. -/
@[grind =]
theorem cast_oddPNat (n : ℕ+) : ((oddPNat n : ℕ+) : ℝ) = 2 * (n : ℝ) - 1 := by
  have h1 : (1 : ℕ) ≤ 2 * (n : ℕ) := by have := n.pos; omega
  rw [coe_oddPNat, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- Real cast formula `((evenPNat n : ℕ+) : ℝ) = 2 * (n : ℝ)`. -/
@[grind =]
theorem cast_evenPNat (n : ℕ+) : ((evenPNat n : ℕ+) : ℝ) = 2 * (n : ℝ) := by
  rw [coe_evenPNat, Nat.cast_mul, Nat.cast_ofNat]

/-- Every `oddPNat n` is not even as a natural number. -/
theorem not_even_oddPNat (n : ℕ+) : ¬ Even ((oddPNat n : ℕ)) := by
  rw [coe_oddPNat, Nat.even_iff]
  have := n.pos
  omega

/-- Every `evenPNat n` is even as a natural number. -/
theorem even_evenPNat (n : ℕ+) : Even ((evenPNat n : ℕ)) :=
  ⟨(n : ℕ), by rw [coe_evenPNat]; ring⟩

/-- Injectivity of `oddPNat`. -/
theorem oddPNat_injective : Function.Injective oddPNat := fun a b hab ↦ by
  have h : ((oddPNat a : ℕ+) : ℕ) = ((oddPNat b : ℕ+) : ℕ) := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab
  rw [coe_oddPNat, coe_oddPNat] at h
  have ha : 0 < (a : ℕ) := a.pos
  have hb : 0 < (b : ℕ) := b.pos
  exact PNat.eq (by omega)

/-- Injectivity of `evenPNat`. -/
theorem evenPNat_injective : Function.Injective evenPNat := fun a b hab ↦ by
  have h : ((evenPNat a : ℕ+) : ℕ) = ((evenPNat b : ℕ+) : ℕ) := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab
  rw [coe_evenPNat, coe_evenPNat] at h
  exact PNat.eq (by omega)

/-- Disjointness of odd and even `ℕ+` embeddings. -/
theorem oddPNat_ne_evenPNat (m n : ℕ+) : oddPNat m ≠ evenPNat n := fun h ↦
  not_even_oddPNat m (h ▸ even_evenPNat n)

private def halfEvenPNat {j : ℕ+} (hj : Even (j : ℕ)) : ℕ+ :=
  ⟨(j : ℕ) / 2, by obtain ⟨k, hk⟩ := hj; have hj0 : 0 < (j : ℕ) := j.pos; omega⟩

private lemma coe_halfEvenPNat {j : ℕ+} (hj : Even (j : ℕ)) :
    (halfEvenPNat hj : ℕ) = (j : ℕ) / 2 := rfl

private def halfOddPNat (j : ℕ+) : ℕ+ :=
  ⟨((j : ℕ) + 1) / 2, by have hj0 : 0 < (j : ℕ) := j.pos; omega⟩

private lemma coe_halfOddPNat (j : ℕ+) : (halfOddPNat j : ℕ) = ((j : ℕ) + 1) / 2 := rfl

/-- Equivalence `ℕ+ ⊕ ℕ+ ≃ ℕ+` sending `Sum.inl n` to `oddPNat n = 2n - 1` and `Sum.inr n` to
`evenPNat n = 2n`. -/
def pnatOddEvenEquiv : ℕ+ ⊕ ℕ+ ≃ ℕ+ where
  toFun := Sum.elim oddPNat evenPNat
  invFun j := if hj : Even (j : ℕ) then Sum.inr (halfEvenPNat hj) else Sum.inl (halfOddPNat j)
  left_inv x := by
    rcases x with n | n
    · dsimp only [Sum.elim_inl]
      split_ifs with h
      · exact False.elim (not_even_oddPNat n h)
      · congr 1; apply PNat.eq; rw [coe_halfOddPNat, coe_oddPNat]
        have hn : 0 < (n : ℕ) := n.pos; omega
    · dsimp only [Sum.elim_inr]
      split_ifs with h
      · congr 1; apply PNat.eq; rw [coe_halfEvenPNat, coe_evenPNat]; omega
      · exact False.elim (h (even_evenPNat n))
  right_inv j := by
    dsimp only
    split_ifs with hj
    · rw [Sum.elim_inr]
      apply PNat.eq; rw [coe_evenPNat, coe_halfEvenPNat]
      obtain ⟨k, hk⟩ := hj; omega
    · rw [Sum.elim_inl]
      apply PNat.eq; rw [coe_oddPNat, coe_halfOddPNat]
      rw [Nat.even_iff] at hj; have hj0 : 0 < (j : ℕ) := j.pos; omega

@[simp, grind =]
theorem pnatOddEvenEquiv_inl (n : ℕ+) : pnatOddEvenEquiv (Sum.inl n) = oddPNat n := by rfl

@[simp, grind =]
theorem pnatOddEvenEquiv_inr (n : ℕ+) : pnatOddEvenEquiv (Sum.inr n) = evenPNat n := by rfl

end ParityPNat

/-! ### Spherical Bessel function `J_{3/2}` and positive roots `z_{3/2, n}` -/

section BesselThreeHalves

/-- Closed form `J_{3/2}(x) = √(2 / (π x)) * (sin x / x - cos x)` for `0 < x`. -/
theorem besselJ_three_halves_eq {x : ℝ} (hx : 0 < x) :
    Real.besselJ (3 / 2) x = √(2 / (π * x)) * (Real.sin x / x - Real.cos x) := by
  have hrec := Real.two_mul_self_mul_besselJ (1 / 2) x
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    Real.besselJ_one_half hx, Real.besselJ_neg_one_half hx] at hrec
  field_simp [hx.ne'] at hrec ⊢
  linarith

/-- Positive-ray zero characterization `J_{3/2}(x) = 0 ↔ sin x = x cos x` for `0 < x`. -/
theorem besselJ_three_halves_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    Real.besselJ (3 / 2) x = 0 ↔ Real.sin x = x * Real.cos x := by
  have hsq : √(2 / (π * x)) ≠ 0 := (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)).ne'
  rw [besselJ_three_halves_eq hx, mul_eq_zero, or_iff_right hsq, sub_eq_zero, div_eq_iff hx.ne',
    mul_comm]

/-- If `sin x = x cos x`, then `cos x ≠ 0`. -/
theorem cos_ne_zero_of_sin_eq_mul_cos {x : ℝ} (h : Real.sin x = x * Real.cos x) :
    Real.cos x ≠ 0 := fun hcos ↦ by
  have hsin : Real.sin x = 0 := by rw [h, hcos, mul_zero]
  have h1 := Real.sin_sq_add_cos_sq x
  rw [hsin, hcos] at h1
  norm_num at h1

/-- If `x ≠ 0` and `sin x = x cos x`, then `sin x ≠ 0`. -/
theorem sin_ne_zero_of_sin_eq_mul_cos {x : ℝ} (hx : x ≠ 0) (h : Real.sin x = x * Real.cos x) :
    Real.sin x ≠ 0 := by
  rw [h]
  exact mul_ne_zero hx (cos_ne_zero_of_sin_eq_mul_cos h)

/-- The `n`-th positive root `z_{3/2, n}` (`n : ℕ+`) of the Bessel function `J_{3/2}`. -/
def besselRoot32 (n : ℕ+) : ℝ := Real.besselJOrderZero (3 / 2) (n : ℕ)

/-- Definitional unfolding of `besselRoot32`. -/
theorem besselRoot32_def (n : ℕ+) :
    besselRoot32 n = Real.besselJOrderZero (3 / 2) (n : ℕ) := by rfl

/-- Strict positivity `0 < z_{3/2, n}` for every `n : ℕ+`. -/
theorem besselRoot32_pos (n : ℕ+) : 0 < besselRoot32 n :=
  Real.besselJOrderZero_pos (by norm_num) (Nat.succ_le_of_lt n.pos)

/-- Strict monotonicity of `n ↦ z_{3/2, n}` on `ℕ+`. -/
theorem strictMono_besselRoot32 : StrictMono besselRoot32 := fun _ _ hab ↦
  Real.strictMono_besselJOrderZero (by norm_num) hab

/-- Every `besselRoot32 n` is a zero of `Real.besselJ (3 / 2)`. -/
@[simp, grind =]
theorem besselJ_besselRoot32 (n : ℕ+) : Real.besselJ (3 / 2) (besselRoot32 n) = 0 :=
  Real.besselJ_besselJOrderZero (by norm_num) (Nat.succ_le_of_lt n.pos)

/-- Transcendental fixed-point equation `sin(z_{3/2, n}) = z_{3/2, n} cos(z_{3/2, n})`. -/
theorem sin_besselRoot32_eq (n : ℕ+) :
    Real.sin (besselRoot32 n) = besselRoot32 n * Real.cos (besselRoot32 n) :=
  (besselJ_three_halves_eq_zero_iff (besselRoot32_pos n)).mp (besselJ_besselRoot32 n)

/-- Nonvanishing `cos(z_{3/2, n}) ≠ 0` for every `n : ℕ+`. -/
theorem cos_besselRoot32_ne_zero (n : ℕ+) : Real.cos (besselRoot32 n) ≠ 0 :=
  cos_ne_zero_of_sin_eq_mul_cos (sin_besselRoot32_eq n)

/-- Nonvanishing `sin(z_{3/2, n}) ≠ 0` for every `n : ℕ+`. -/
theorem sin_besselRoot32_ne_zero (n : ℕ+) : Real.sin (besselRoot32 n) ≠ 0 :=
  sin_ne_zero_of_sin_eq_mul_cos (besselRoot32_pos n).ne' (sin_besselRoot32_eq n)

/-- Positive zeros of `Real.besselJ (3 / 2)` are precisely `besselRoot32 n` (`n : ℕ+`). -/
theorem besselJ_three_halves_eq_zero_iff_exists_besselRoot32 {x : ℝ} (hx : 0 < x) :
    Real.besselJ (3 / 2) x = 0 ↔ ∃ n : ℕ+, x = besselRoot32 n := by
  rw [Real.besselJ_eq_zero_iff_exists_besselJOrderZero (by norm_num) hx]
  exact ⟨fun ⟨m, hm, hxm⟩ ↦ ⟨⟨m, hm⟩, hxm⟩, fun ⟨n, hxn⟩ ↦ ⟨n, Nat.succ_le_of_lt n.pos, hxn⟩⟩

/-- Positive solutions of `sin x = x cos x` are precisely `besselRoot32 n` (`n : ℕ+`). -/
theorem sin_eq_mul_cos_iff_exists_besselRoot32 {x : ℝ} (hx : 0 < x) :
    Real.sin x = x * Real.cos x ↔ ∃ n : ℕ+, x = besselRoot32 n := by
  rw [← besselJ_three_halves_eq_zero_iff hx,
    besselJ_three_halves_eq_zero_iff_exists_besselRoot32 hx]

end BesselThreeHalves

/-! ### Eigenvalues, normalization factor `Λ_j`, and eigenfunctions (`j : ℕ+`) -/

section Eigenmodes

/-- Standard Wiener eigenvalue `λ_j = (j - 1 / 2)² π²` (`j : ℕ+`). -/
def wienerEigenvalue (j : ℕ+) : ℝ := ((j : ℝ) - 1 / 2) ^ 2 * π ^ 2

/-- Definitional unfolding of `wienerEigenvalue`. -/
theorem wienerEigenvalue_def (j : ℕ+) :
    wienerEigenvalue j = ((j : ℝ) - 1 / 2) ^ 2 * π ^ 2 := by rfl

@[simp, grind =]
theorem wienerEigenvalue_apply (j : ℕ+) :
    wienerEigenvalue j = ((j : ℝ) - 1 / 2) ^ 2 * π ^ 2 := by rfl

/-- Strict positivity `0 < wienerEigenvalue j` for every `j : ℕ+`. -/
theorem wienerEigenvalue_pos (j : ℕ+) : 0 < wienerEigenvalue j := by
  have hj : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt j.pos)
  rw [wienerEigenvalue_def]
  exact mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos Real.pi_pos)

/-- Square-root formula `√(wienerEigenvalue j) = (j - 1 / 2) π`. -/
@[grind =]
theorem sqrt_wienerEigenvalue (j : ℕ+) : √(wienerEigenvalue j) = ((j : ℝ) - 1 / 2) * π := by
  have hj : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt j.pos)
  have hnn : 0 ≤ ((j : ℝ) - 1 / 2) * π := mul_nonneg (by linarith) Real.pi_pos.le
  rw [wienerEigenvalue_def, show ((j : ℝ) - 1 / 2) ^ 2 * π ^ 2 = (((j : ℝ) - 1 / 2) * π) ^ 2 by
    ring, Real.sqrt_sq hnn]

/-- Demeaned Wiener eigenvalue `λ_j^μ = j² π²` (`j : ℕ+`). -/
def demeanedEigenvalue (j : ℕ+) : ℝ := (j : ℝ) ^ 2 * π ^ 2

/-- Definitional unfolding of `demeanedEigenvalue`. -/
theorem demeanedEigenvalue_def (j : ℕ+) : demeanedEigenvalue j = (j : ℝ) ^ 2 * π ^ 2 := by rfl

@[simp, grind =]
theorem demeanedEigenvalue_apply (j : ℕ+) : demeanedEigenvalue j = (j : ℝ) ^ 2 * π ^ 2 := by rfl

/-- Strict positivity `0 < demeanedEigenvalue j` for every `j : ℕ+`. -/
theorem demeanedEigenvalue_pos (j : ℕ+) : 0 < demeanedEigenvalue j := by
  rw [demeanedEigenvalue_def]
  exact mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr j.pos)) (sq_pos_of_pos Real.pi_pos)

/-- Square-root formula `√(demeanedEigenvalue j) = j π`. -/
@[grind =]
theorem sqrt_demeanedEigenvalue (j : ℕ+) : √(demeanedEigenvalue j) = (j : ℝ) * π := by
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hnn : 0 ≤ (j : ℝ) * π := by positivity
  rw [demeanedEigenvalue_def, show (j : ℝ) ^ 2 * π ^ 2 = ((j : ℝ) * π) ^ 2 by ring,
    Real.sqrt_sq hnn]

/-- Detrended Wiener eigenvalue `λ_j^τ` (`j : ℕ+`): `(j + 1)² π²` for odd `j = 2n - 1` and
`4 z_{3/2, j / 2}²` for even `j = 2n`. -/
def detrendedEigenvalue (j : ℕ+) : ℝ :=
  if h : Even (j : ℕ) then
    4 * (besselRoot32 ⟨(j : ℕ) / 2, by obtain ⟨k, hk⟩ := h; have := j.pos; omega⟩) ^ 2
  else ((j : ℝ) + 1) ^ 2 * π ^ 2

/-- Definitional unfolding of `detrendedEigenvalue`. -/
theorem detrendedEigenvalue_def (j : ℕ+) :
    detrendedEigenvalue j =
      if h : Even (j : ℕ) then
        4 * (besselRoot32 ⟨(j : ℕ) / 2, by obtain ⟨k, hk⟩ := h; have := j.pos; omega⟩) ^ 2
      else ((j : ℝ) + 1) ^ 2 * π ^ 2 := by rfl

/-- Odd-index detrended eigenvalue in `(j + 1)² π²` form. -/
theorem detrendedEigenvalue_oddPNat_eq_add_one (n : ℕ+) :
    detrendedEigenvalue (oddPNat n) = ((oddPNat n : ℝ) + 1) ^ 2 * π ^ 2 := by
  rw [detrendedEigenvalue_def]
  split_ifs with h
  · exact False.elim (not_even_oddPNat n h)
  · rfl

/-- Odd-index detrended eigenvalue `λ_{2n - 1}^τ = 4 n² π²`. -/
@[grind =]
theorem detrendedEigenvalue_oddPNat (n : ℕ+) :
    detrendedEigenvalue (oddPNat n) = 4 * (n : ℝ) ^ 2 * π ^ 2 := by
  rw [detrendedEigenvalue_oddPNat_eq_add_one, cast_oddPNat]
  ring

/-- Even-index detrended eigenvalue `λ_{2n}^τ = 4 z_{3/2, n}²`. -/
@[grind =]
theorem detrendedEigenvalue_evenPNat (n : ℕ+) :
    detrendedEigenvalue (evenPNat n) = 4 * (besselRoot32 n) ^ 2 := by
  rw [detrendedEigenvalue_def]
  split_ifs with h
  · congr 3; apply PNat.eq; simp only [PNat.mk_coe, coe_evenPNat]; omega
  · exact False.elim (h (even_evenPNat n))

/-- Strict positivity `0 < detrendedEigenvalue j` for every `j : ℕ+`. -/
theorem detrendedEigenvalue_pos (j : ℕ+) : 0 < detrendedEigenvalue j := by
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
  · rw [pnatOddEvenEquiv_inl, detrendedEigenvalue_oddPNat]
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    positivity
  · rw [pnatOddEvenEquiv_inr, detrendedEigenvalue_evenPNat]
    have hz := besselRoot32_pos n
    positivity

/-- Square-root formula `√(λ_{2n - 1}^τ) = 2 n π`. -/
@[grind =]
theorem sqrt_detrendedEigenvalue_oddPNat (n : ℕ+) :
    √(detrendedEigenvalue (oddPNat n)) = 2 * (n : ℝ) * π := by
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hnn : 0 ≤ 2 * (n : ℝ) * π := by positivity
  rw [detrendedEigenvalue_oddPNat, show 4 * (n : ℝ) ^ 2 * π ^ 2 = (2 * (n : ℝ) * π) ^ 2 by ring,
    Real.sqrt_sq hnn]

/-- Square-root formula `√(λ_{2n}^τ) = 2 z_{3/2, n}`. -/
@[grind =]
theorem sqrt_detrendedEigenvalue_evenPNat (n : ℕ+) :
    √(detrendedEigenvalue (evenPNat n)) = 2 * besselRoot32 n := by
  have hnn : 0 ≤ 2 * besselRoot32 n := by linarith [besselRoot32_pos n]
  rw [detrendedEigenvalue_evenPNat, show 4 * (besselRoot32 n) ^ 2 = (2 * besselRoot32 n) ^ 2 by
    ring, Real.sqrt_sq hnn]

/-- Brownian bridge eigenvalue `j² π²` (`j : ℕ+`). -/
def bridgeEigenvalue (j : ℕ+) : ℝ := (j : ℝ) ^ 2 * π ^ 2

/-- Definitional unfolding of `bridgeEigenvalue`. -/
theorem bridgeEigenvalue_def (j : ℕ+) : bridgeEigenvalue j = (j : ℝ) ^ 2 * π ^ 2 := by rfl

@[simp, grind =]
theorem bridgeEigenvalue_apply (j : ℕ+) : bridgeEigenvalue j = (j : ℝ) ^ 2 * π ^ 2 := by rfl

/-- Strict positivity `0 < bridgeEigenvalue j` for every `j : ℕ+`. -/
theorem bridgeEigenvalue_pos (j : ℕ+) : 0 < bridgeEigenvalue j := by
  rw [bridgeEigenvalue_def]
  exact mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr j.pos)) (sq_pos_of_pos Real.pi_pos)

/-- Square-root formula `√(bridgeEigenvalue j) = j π`. -/
@[grind =]
theorem sqrt_bridgeEigenvalue (j : ℕ+) : √(bridgeEigenvalue j) = (j : ℝ) * π := by
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hnn : 0 ≤ (j : ℝ) * π := by positivity
  rw [bridgeEigenvalue_def, show (j : ℝ) ^ 2 * π ^ 2 = ((j : ℝ) * π) ^ 2 by ring, Real.sqrt_sq hnn]

/-- Detrended Wiener normalization constant `Λ_j = 2 (sin(√(λ_j^τ) / 2))^{-2}` (`j : ℕ+`). -/
def detrendedNormFactor (j : ℕ+) : ℝ := 2 * (Real.sin (√(detrendedEigenvalue j) / 2)) ^ (-2 : ℤ)

/-- Definitional unfolding of `detrendedNormFactor`. -/
theorem detrendedNormFactor_def (j : ℕ+) :
    detrendedNormFactor j = 2 * (Real.sin (√(detrendedEigenvalue j) / 2)) ^ (-2 : ℤ) := by rfl

/-- Even-index normalization factor `Λ_{2n} = 2 (sin(z_{3/2, n}))^{-2}`. -/
@[grind =]
theorem detrendedNormFactor_evenPNat (n : ℕ+) :
    detrendedNormFactor (evenPNat n) = 2 * (Real.sin (besselRoot32 n)) ^ (-2 : ℤ) := by
  rw [detrendedNormFactor_def, sqrt_detrendedEigenvalue_evenPNat]
  congr 3; ring

/-- Strict positivity `0 < Λ_{2n}` for every `n : ℕ+`. -/
theorem detrendedNormFactor_evenPNat_pos (n : ℕ+) : 0 < detrendedNormFactor (evenPNat n) := by
  rw [detrendedNormFactor_evenPNat, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  exact mul_pos zero_lt_two (inv_pos.mpr (sq_pos_of_ne_zero (sin_besselRoot32_ne_zero n)))

/-- Standard Wiener eigenfunction `f_j(t) = √2 sin((j - 1 / 2) π t)`. -/
def wienerEigenfun (j : ℕ+) (t : ℝ) : ℝ := √2 * Real.sin (((j : ℝ) - 1 / 2) * π * t)

/-- Definitional unfolding of `wienerEigenfun`. -/
theorem wienerEigenfun_def (j : ℕ+) (t : ℝ) :
    wienerEigenfun j t = √2 * Real.sin (((j : ℝ) - 1 / 2) * π * t) := by rfl

@[simp, grind =]
theorem wienerEigenfun_apply (j : ℕ+) (t : ℝ) :
    wienerEigenfun j t = √2 * Real.sin (((j : ℝ) - 1 / 2) * π * t) := by rfl

/-- Continuity of `wienerEigenfun j` on `ℝ`. -/
@[fun_prop]
theorem continuous_wienerEigenfun (j : ℕ+) : Continuous (wienerEigenfun j) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Bundled continuous standard Wiener eigenfunction on `Set.Icc (0 : ℝ) 1`. -/
def wienerEigenfunMap (j : ℕ+) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ wienerEigenfun j t, (continuous_wienerEigenfun j).comp continuous_subtype_val⟩

/-- Definitional unfolding of `wienerEigenfunMap`. -/
theorem wienerEigenfunMap_def (j : ℕ+) :
    ⇑(wienerEigenfunMap j) = fun t : Set.Icc (0 : ℝ) 1 ↦ wienerEigenfun j t := by rfl

@[simp, grind =]
theorem wienerEigenfunMap_apply (j : ℕ+) (t : Set.Icc (0 : ℝ) 1) :
    wienerEigenfunMap j t = wienerEigenfun j t := by rfl

/-- Demeaned Wiener eigenfunction `f_j^μ(t) = √2 cos(j π t)`. -/
def demeanedEigenfun (j : ℕ+) (t : ℝ) : ℝ := √2 * Real.cos ((j : ℝ) * π * t)

/-- Definitional unfolding of `demeanedEigenfun`. -/
theorem demeanedEigenfun_def (j : ℕ+) (t : ℝ) :
    demeanedEigenfun j t = √2 * Real.cos ((j : ℝ) * π * t) := by rfl

@[simp, grind =]
theorem demeanedEigenfun_apply (j : ℕ+) (t : ℝ) :
    demeanedEigenfun j t = √2 * Real.cos ((j : ℝ) * π * t) := by rfl

/-- Continuity of `demeanedEigenfun j` on `ℝ`. -/
@[fun_prop]
theorem continuous_demeanedEigenfun (j : ℕ+) : Continuous (demeanedEigenfun j) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Bundled continuous demeaned Wiener eigenfunction on `Set.Icc (0 : ℝ) 1`. -/
def demeanedEigenfunMap (j : ℕ+) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ demeanedEigenfun j t, (continuous_demeanedEigenfun j).comp continuous_subtype_val⟩

/-- Definitional unfolding of `demeanedEigenfunMap`. -/
theorem demeanedEigenfunMap_def (j : ℕ+) :
    ⇑(demeanedEigenfunMap j) = fun t : Set.Icc (0 : ℝ) 1 ↦ demeanedEigenfun j t := by rfl

@[simp, grind =]
theorem demeanedEigenfunMap_apply (j : ℕ+) (t : Set.Icc (0 : ℝ) 1) :
    demeanedEigenfunMap j t = demeanedEigenfun j t := by rfl

/-- Detrended Wiener eigenfunction `f_j^τ(t)`: `√2 cos((j + 1) π t)` for odd `j` and
`(-1)^((j + 2) / 2) √Λ_j sin(√(λ_j^τ) (t - 1 / 2))` for even `j`. -/
def detrendedEigenfun (j : ℕ+) (t : ℝ) : ℝ :=
  if Even (j : ℕ) then
    (-1 : ℝ) ^ (((j : ℕ) + 2) / 2) * √(detrendedNormFactor j) *
      Real.sin (√(detrendedEigenvalue j) * (t - 1 / 2))
  else √2 * Real.cos (((j : ℝ) + 1) * π * t)

/-- Definitional unfolding of `detrendedEigenfun`. -/
theorem detrendedEigenfun_def (j : ℕ+) (t : ℝ) :
    detrendedEigenfun j t =
      if Even (j : ℕ) then
        (-1 : ℝ) ^ (((j : ℕ) + 2) / 2) * √(detrendedNormFactor j) *
          Real.sin (√(detrendedEigenvalue j) * (t - 1 / 2))
      else √2 * Real.cos (((j : ℝ) + 1) * π * t) := by rfl

/-- Odd-index detrended eigenfunction in `(j + 1) π t` form. -/
theorem detrendedEigenfun_oddPNat_eq_add_one (n : ℕ+) (t : ℝ) :
    detrendedEigenfun (oddPNat n) t = √2 * Real.cos (((oddPNat n : ℝ) + 1) * π * t) := by
  rw [detrendedEigenfun_def]
  split_ifs with h
  · exact False.elim (not_even_oddPNat n h)
  · rfl

/-- Odd-index detrended eigenfunction `f_{2n - 1}^τ(t) = √2 cos(2 n π t)`. -/
@[grind =]
theorem detrendedEigenfun_oddPNat (n : ℕ+) (t : ℝ) :
    detrendedEigenfun (oddPNat n) t = √2 * Real.cos (2 * (n : ℝ) * π * t) := by
  rw [detrendedEigenfun_oddPNat_eq_add_one, cast_oddPNat]
  congr 2; ring

/-- Even-index detrended eigenfunction
`f_{2n}^τ(t) = (-1)^(n + 1) √(Λ_{2n}) sin(2 z_{3/2, n} (t - 1 / 2))`. -/
@[grind =]
theorem detrendedEigenfun_evenPNat (n : ℕ+) (t : ℝ) :
    detrendedEigenfun (evenPNat n) t =
      (-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n)) *
        Real.sin (2 * besselRoot32 n * (t - 1 / 2)) := by
  rw [detrendedEigenfun_def]
  split_ifs with h
  · rw [sqrt_detrendedEigenvalue_evenPNat, coe_evenPNat,
      show (2 * (n : ℕ) + 2) / 2 = (n : ℕ) + 1 by omega]
  · exact False.elim (h (even_evenPNat n))

/-- Continuity of `detrendedEigenfun j` on `ℝ`. -/
@[fun_prop]
theorem continuous_detrendedEigenfun (j : ℕ+) : Continuous (detrendedEigenfun j) := by
  by_cases hj : Even (j : ℕ)
  · have heq : detrendedEigenfun j = fun t ↦
        (-1 : ℝ) ^ (((j : ℕ) + 2) / 2) * √(detrendedNormFactor j) *
          Real.sin (√(detrendedEigenvalue j) * (t - 1 / 2)) := by
      ext t; rw [detrendedEigenfun_def]; split_ifs; rfl
    rw [heq]
    exact continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  · have heq : detrendedEigenfun j = fun t ↦ √2 * Real.cos (((j : ℝ) + 1) * π * t) := by
      ext t; rw [detrendedEigenfun_def]; split_ifs; rfl
    rw [heq]
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Bundled continuous detrended Wiener eigenfunction on `Set.Icc (0 : ℝ) 1`. -/
def detrendedEigenfunMap (j : ℕ+) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ detrendedEigenfun j t, (continuous_detrendedEigenfun j).comp continuous_subtype_val⟩

/-- Definitional unfolding of `detrendedEigenfunMap`. -/
theorem detrendedEigenfunMap_def (j : ℕ+) :
    ⇑(detrendedEigenfunMap j) = fun t : Set.Icc (0 : ℝ) 1 ↦ detrendedEigenfun j t := by rfl

@[simp, grind =]
theorem detrendedEigenfunMap_apply (j : ℕ+) (t : Set.Icc (0 : ℝ) 1) :
    detrendedEigenfunMap j t = detrendedEigenfun j t := by rfl

/-- Brownian bridge eigenfunction `√2 sin(j π t)`. -/
def bridgeEigenfun (j : ℕ+) (t : ℝ) : ℝ := √2 * Real.sin ((j : ℝ) * π * t)

/-- Definitional unfolding of `bridgeEigenfun`. -/
theorem bridgeEigenfun_def (j : ℕ+) (t : ℝ) :
    bridgeEigenfun j t = √2 * Real.sin ((j : ℝ) * π * t) := by rfl

@[simp, grind =]
theorem bridgeEigenfun_apply (j : ℕ+) (t : ℝ) :
    bridgeEigenfun j t = √2 * Real.sin ((j : ℝ) * π * t) := by rfl

/-- Continuity of `bridgeEigenfun j` on `ℝ`. -/
@[fun_prop]
theorem continuous_bridgeEigenfun (j : ℕ+) : Continuous (bridgeEigenfun j) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Bundled continuous Brownian bridge eigenfunction on `Set.Icc (0 : ℝ) 1`. -/
def bridgeEigenfunMap (j : ℕ+) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ bridgeEigenfun j t, (continuous_bridgeEigenfun j).comp continuous_subtype_val⟩

/-- Definitional unfolding of `bridgeEigenfunMap`. -/
theorem bridgeEigenfunMap_def (j : ℕ+) :
    ⇑(bridgeEigenfunMap j) = fun t : Set.Icc (0 : ℝ) 1 ↦ bridgeEigenfun j t := by rfl

@[simp, grind =]
theorem bridgeEigenfunMap_apply (j : ℕ+) (t : Set.Icc (0 : ℝ) 1) :
    bridgeEigenfunMap j t = bridgeEigenfun j t := by rfl

/-! ### Special-point evaluations of eigenmodes -/

private lemma cos_nat_mul_pi_sq (k : ℕ) : (Real.cos ((k : ℝ) * π)) ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq ((k : ℝ) * π)
  rw [Real.sin_nat_mul_pi] at h1
  linarith

private lemma sin_nat_sub_half_mul_pi (k : ℕ) :
    Real.sin (((k : ℝ) - 1 / 2) * π) = -Real.cos ((k : ℝ) * π) := by
  rw [show ((k : ℝ) - 1 / 2) * π = (k : ℝ) * π - π / 2 by ring, Real.sin_sub, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ring

private lemma cos_nat_sub_half_mul_pi (k : ℕ) : Real.cos (((k : ℝ) - 1 / 2) * π) = 0 := by
  rw [show ((k : ℝ) - 1 / 2) * π = (k : ℝ) * π - π / 2 by ring, Real.cos_sub, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.sin_nat_mul_pi]
  ring

/-- Pointwise variance-term simplification
`f_j(t)² / λ_j = 8 sin²((j - 1 / 2) π t) / ((2j - 1)² π²)` used in Proof 1. -/
@[grind =]
theorem wienerEigenfun_sq_div_eigenvalue (j : ℕ+) (t : ℝ) :
    (wienerEigenfun j t) ^ 2 / wienerEigenvalue j =
      8 * Real.sin (((j : ℝ) - 1 / 2) * π * t) ^ 2 / ((2 * (j : ℝ) - 1) ^ 2 * π ^ 2) := by
  have hj : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt j.pos)
  have hne1 : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : (j : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [wienerEigenfun_apply, wienerEigenvalue_apply, mul_pow, Real.sq_sqrt zero_le_two]
  field_simp [hne1, hne2, hpi]
  ring

/-- Endpoint evaluation `f_j(1)² = 2` for standard Wiener eigenfunctions. -/
@[grind =]
theorem wienerEigenfun_one_sq (j : ℕ+) : (wienerEigenfun j 1) ^ 2 = 2 := by
  rw [wienerEigenfun_apply, mul_one, sin_nat_sub_half_mul_pi, mul_pow, Real.sq_sqrt zero_le_two,
    neg_sq, cos_nat_mul_pi_sq, mul_one]

/-- Endpoint evaluation `f_j^μ(1)² = 2` for demeaned Wiener eigenfunctions. -/
@[grind =]
theorem demeanedEigenfun_one_sq (j : ℕ+) : (demeanedEigenfun j 1) ^ 2 = 2 := by
  rw [demeanedEigenfun_apply, mul_one, mul_pow, Real.sq_sqrt zero_le_two, cos_nat_mul_pi_sq,
    mul_one]

/-- Midpoint vanishing `f_{2n}^τ(1 / 2) = 0` for even-index detrended Wiener eigenfunctions. -/
@[grind =]
theorem detrendedEigenfun_evenPNat_half (n : ℕ+) : detrendedEigenfun (evenPNat n) (1 / 2) = 0 := by
  rw [detrendedEigenfun_evenPNat, sub_self, mul_zero, Real.sin_zero, mul_zero]

/-- Midpoint evaluation `f_{2n - 1}^τ(1 / 2)² = 2` for odd-index detrended Wiener eigenfunctions. -/
@[grind =]
theorem detrendedEigenfun_oddPNat_half_sq (n : ℕ+) :
    (detrendedEigenfun (oddPNat n) (1 / 2)) ^ 2 = 2 := by
  rw [detrendedEigenfun_oddPNat, show 2 * (n : ℝ) * π * (1 / 2) = (n : ℝ) * π by ring, mul_pow,
    Real.sq_sqrt zero_le_two, cos_nat_mul_pi_sq, mul_one]

/-- Midpoint vanishing `bridgeEigenfun (evenPNat n) (1 / 2) = 0` for even-index bridge modes. -/
@[grind =]
theorem bridgeEigenfun_evenPNat_half (n : ℕ+) : bridgeEigenfun (evenPNat n) (1 / 2) = 0 := by
  rw [bridgeEigenfun_apply, cast_evenPNat, show 2 * (n : ℝ) * π * (1 / 2) = (n : ℝ) * π by ring,
    Real.sin_nat_mul_pi, mul_zero]

/-- Midpoint evaluation `bridgeEigenfun (oddPNat n) (1 / 2)² = 2` for odd-index bridge modes. -/
@[grind =]
theorem bridgeEigenfun_oddPNat_half_sq (n : ℕ+) :
    (bridgeEigenfun (oddPNat n) (1 / 2)) ^ 2 = 2 := by
  rw [bridgeEigenfun_apply, cast_oddPNat,
    show (2 * (n : ℝ) - 1) * π * (1 / 2) = ((n : ℝ) - 1 / 2) * π by ring,
    sin_nat_sub_half_mul_pi, mul_pow, Real.sq_sqrt zero_le_two, neg_sq, cos_nat_mul_pi_sq, mul_one]

end Eigenmodes

/-! ### `L²([0, 1])` orthonormality and trend orthogonality -/

section OrthonormalityAndTrend

private lemma integral_harmonic_eq {h d : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hh : ∀ s : ℝ, HasDerivAt h (d s) s) (hd : ∀ s : ℝ, HasDerivAt d (-ω ^ 2 * h s) s)
    (a b : ℝ) : ∫ s in a..b, h s = (d a - d b) / ω ^ 2 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun s ↦ (hh s).continuousAt
  have hanti : ∀ s ∈ uIcc a b, HasDerivAt (fun x ↦ -d x / ω ^ 2) (h s) s := fun s _ ↦
    ((hd s).neg.div_const (ω ^ 2)).congr_deriv (by field_simp [hω])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hc.intervalIntegrable a b)]
  ring

private lemma integral_mul_harmonic_eq {h d : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hh : ∀ s : ℝ, HasDerivAt h (d s) s) (hd : ∀ s : ℝ, HasDerivAt d (-ω ^ 2 * h s) s)
    (a b : ℝ) : ∫ s in a..b, s * h s = ((h b - b * d b) - (h a - a * d a)) / ω ^ 2 := by
  have hc : Continuous (fun s : ℝ ↦ s * h s) :=
    continuous_id.mul (continuous_iff_continuousAt.mpr fun s ↦ (hh s).continuousAt)
  have hanti : ∀ s ∈ uIcc a b, HasDerivAt (fun x ↦ (h x - x * d x) / ω ^ 2) (s * h s) s :=
    fun s _ ↦ (((hh s).sub ((hasDerivAt_id' s).mul (hd s))).div_const (ω ^ 2)).congr_deriv
      (by field_simp [hω]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hc.intervalIntegrable a b)]
  ring

private lemma integral_harmonic_sq_eq {h d : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hh : ∀ s : ℝ, HasDerivAt h (d s) s) (hd : ∀ s : ℝ, HasDerivAt d (-ω ^ 2 * h s) s) :
    ∫ s in (0 : ℝ)..1, (h s) ^ 2 =
      (ω ^ 2 * (h 1) ^ 2 + (d 1) ^ 2 - h 1 * d 1 + h 0 * d 0) / (2 * ω ^ 2) := by
  have hc : Continuous (fun s : ℝ ↦ (h s) ^ 2) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hh s).continuousAt).pow 2
  let F : ℝ → ℝ := fun x ↦ ((ω ^ 2 * (h x) ^ 2 + (d x) ^ 2) * x - h x * d x) / (2 * ω ^ 2)
  have hanti : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((h s) ^ 2) s := fun s _ ↦ by
    have hE : HasDerivAt (fun x ↦ ω ^ 2 * (h x) ^ 2 + (d x) ^ 2) 0 s :=
      ((((hh s).pow 2).const_mul (ω ^ 2)).add ((hd s).pow 2)).congr_deriv (by ring)
    have hhd : HasDerivAt (fun x ↦ h x * d x) (d s * d s + h s * (-ω ^ 2 * h s)) s :=
      (hh s).mul (hd s)
    exact (((hE.mul (hasDerivAt_id' s)).sub hhd).div_const (2 * ω ^ 2)).congr_deriv
      (by field_simp [hω]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hc.intervalIntegrable 0 1)]
  dsimp [F]; ring

private lemma integral_harmonic_mul_eq {h₁ d₁ h₂ d₂ : ℝ → ℝ} {ω₁ ω₂ : ℝ} (hω : ω₁ ^ 2 ≠ ω₂ ^ 2)
    (hh₁ : ∀ s : ℝ, HasDerivAt h₁ (d₁ s) s) (hd₁ : ∀ s : ℝ, HasDerivAt d₁ (-ω₁ ^ 2 * h₁ s) s)
    (hh₂ : ∀ s : ℝ, HasDerivAt h₂ (d₂ s) s) (hd₂ : ∀ s : ℝ, HasDerivAt d₂ (-ω₂ ^ 2 * h₂ s) s) :
    ∫ s in (0 : ℝ)..1, h₁ s * h₂ s =
      ((d₁ 1 * h₂ 1 - h₁ 1 * d₂ 1) - (d₁ 0 * h₂ 0 - h₁ 0 * d₂ 0)) / (ω₂ ^ 2 - ω₁ ^ 2) := by
  have hc₁ : Continuous h₁ := continuous_iff_continuousAt.mpr fun s ↦ (hh₁ s).continuousAt
  have hc₂ : Continuous h₂ := continuous_iff_continuousAt.mpr fun s ↦ (hh₂ s).continuousAt
  have hne : ω₂ ^ 2 - ω₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hω.symm
  let F : ℝ → ℝ := fun x ↦ (d₁ x * h₂ x - h₁ x * d₂ x) / (ω₂ ^ 2 - ω₁ ^ 2)
  have hanti : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (h₁ s * h₂ s) s := fun s _ ↦
    ((((hd₁ s).mul (hh₂ s)).sub ((hh₁ s).mul (hd₂ s))).div_const (ω₂ ^ 2 - ω₁ ^ 2)).congr_deriv
      (by field_simp [hne]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti ((hc₁.mul hc₂).intervalIntegrable 0 1)]
  dsimp [F]; ring

private lemma hasDerivAt_sin_mode (c ω s₀ s : ℝ) :
    HasDerivAt (fun x ↦ c * Real.sin (ω * (x - s₀))) (c * ω * Real.cos (ω * (s - s₀))) s ∧
      HasDerivAt (fun x ↦ c * ω * Real.cos (ω * (x - s₀)))
        (-ω ^ 2 * (c * Real.sin (ω * (s - s₀)))) s := by
  have hu : HasDerivAt (fun x : ℝ ↦ ω * (x - s₀)) ω s :=
    (((hasDerivAt_id' s).sub_const s₀).const_mul ω).congr_deriv (by ring)
  exact ⟨(((Real.hasDerivAt_sin _).comp s hu).const_mul c).congr_deriv (by ring),
    (((Real.hasDerivAt_cos _).comp s hu).const_mul (c * ω)).congr_deriv (by ring)⟩

private lemma hasDerivAt_cos_mode (c ω s : ℝ) :
    HasDerivAt (fun x ↦ c * Real.cos (ω * x)) (-c * ω * Real.sin (ω * s)) s ∧
      HasDerivAt (fun x ↦ -c * ω * Real.sin (ω * x)) (-ω ^ 2 * (c * Real.cos (ω * s))) s := by
  have hu : HasDerivAt (fun x : ℝ ↦ ω * x) ω s :=
    ((hasDerivAt_id' s).const_mul ω).congr_deriv (by ring)
  exact ⟨(((Real.hasDerivAt_cos _).comp s hu).const_mul c).congr_deriv (by ring),
    (((Real.hasDerivAt_sin _).comp s hu).const_mul (-c * ω)).congr_deriv (by ring)⟩

private lemma inner_toLp_Icc_eq_intervalIntegral (g₁ g₂ : C(Set.Icc (0 : ℝ) 1, ℝ))
    {g₁' g₂' : ℝ → ℝ} (hg₁ : ∀ t : Set.Icc (0 : ℝ) 1, g₁ t = g₁' t)
    (hg₂ : ∀ t : Set.Icc (0 : ℝ) 1, g₂ t = g₂' t) :
    let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
    ⟪g₁.toLp 2 μ ℝ, g₂.toLp 2 μ ℝ⟫_ℝ = ∫ s in (0 : ℝ)..1, g₁' s * g₂' s := by
  intro μ
  rw [L2.inner_def]
  have hae : (∫ x : Set.Icc (0 : ℝ) 1, ⟪(g₁.toLp 2 μ ℝ) x, (g₂.toLp 2 μ ℝ) x⟫_ℝ ∂μ) =
      ∫ x : Set.Icc (0 : ℝ) 1, g₁ x * g₂ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [g₁.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      g₂.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hae]
  exact integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun t ↦ by rw [hg₁, hg₂]

private lemma orthonormal_toLp_Icc_of_intervalIntegral {ι : Type*}
    (f : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (f' : ι → ℝ → ℝ)
    (hf : ∀ (i : ι) (t : Set.Icc (0 : ℝ) 1), f i t = f' i t)
    (hdiag : ∀ i : ι, ∫ s in (0 : ℝ)..1, (f' i s) ^ 2 = 1)
    (hoff : ∀ {i j : ι}, i ≠ j → ∫ s in (0 : ℝ)..1, f' i s * f' j s = 0) :
    Orthonormal ℝ
      (fun i : ι ↦ (f i).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) :=
  by
    classical
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [inner_toLp_Icc_eq_intervalIntegral (f i) (f j) (hf i) (hf j)]
    split_ifs with hij
    · subst hij; simpa only [sq] using hdiag i
    · exact hoff hij

private lemma wiener_mode_deriv (j : ℕ+) :
    let ω := ((j : ℝ) - 1 / 2) * π
    ∃ d : ℝ → ℝ, ω ≠ 0 ∧ ω ^ 2 = wienerEigenvalue j ∧ wienerEigenfun j 0 = 0 ∧ d 1 = 0 ∧
      (∀ s : ℝ, HasDerivAt (wienerEigenfun j) (d s) s) ∧
      (∀ s : ℝ, HasDerivAt d (-ω ^ 2 * wienerEigenfun j s) s) := by
  intro ω
  let d : ℝ → ℝ := fun s ↦ √2 * ω * Real.cos (ω * s)
  have hj : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt j.pos)
  have hω : ω ≠ 0 := mul_ne_zero (by linarith) Real.pi_ne_zero
  have hfn : wienerEigenfun j = fun x : ℝ ↦ √2 * Real.sin (ω * (x - 0)) := by
    ext x; simp [ω, mul_assoc]
  have hdf : d = fun x : ℝ ↦ √2 * ω * Real.cos (ω * (x - 0)) := by ext x; simp [d]
  refine ⟨d, hω, by rw [wienerEigenvalue_def]; dsimp [ω]; ring, by simp, ?_,
    fun s ↦ hfn ▸ hdf ▸ (hasDerivAt_sin_mode √2 ω 0 s).1,
    fun s ↦ hfn ▸ hdf ▸ (hasDerivAt_sin_mode √2 ω 0 s).2⟩
  dsimp [d, ω]; rw [mul_one, cos_nat_sub_half_mul_pi, mul_zero]

private lemma demeaned_mode_deriv (j : ℕ+) :
    let ω := (j : ℝ) * π
    ∃ d : ℝ → ℝ, ω ≠ 0 ∧ ω ^ 2 = demeanedEigenvalue j ∧ demeanedEigenfun j 0 = √2 ∧
      d 0 = 0 ∧ d 1 = 0 ∧
      (∀ s : ℝ, HasDerivAt (demeanedEigenfun j) (d s) s) ∧
      (∀ s : ℝ, HasDerivAt d (-ω ^ 2 * demeanedEigenfun j s) s) := by
  intro ω
  let d : ℝ → ℝ := fun s ↦ -√2 * ω * Real.sin (ω * s)
  have hj : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
  have hω : ω ≠ 0 := mul_ne_zero hj.ne' Real.pi_ne_zero
  have hfn : demeanedEigenfun j = fun x : ℝ ↦ √2 * Real.cos (ω * x) := by
    ext x; simp [ω, mul_assoc]
  refine ⟨d, hω, by rw [demeanedEigenvalue_def]; dsimp [ω]; ring, by simp,
    by simp [d], by dsimp [d, ω]; rw [mul_one, Real.sin_nat_mul_pi, mul_zero],
    fun s ↦ hfn ▸ (hasDerivAt_cos_mode √2 ω s).1,
    fun s ↦ hfn ▸ (hasDerivAt_cos_mode √2 ω s).2⟩

private lemma bridge_mode_deriv (j : ℕ+) :
    let ω := (j : ℝ) * π
    ∃ d : ℝ → ℝ, ω ≠ 0 ∧ ω ^ 2 = bridgeEigenvalue j ∧
      bridgeEigenfun j 0 = 0 ∧ bridgeEigenfun j 1 = 0 ∧ (d 1) ^ 2 = 2 * ω ^ 2 ∧
      (∀ s : ℝ, HasDerivAt (bridgeEigenfun j) (d s) s) ∧
      (∀ s : ℝ, HasDerivAt d (-ω ^ 2 * bridgeEigenfun j s) s) := by
  intro ω
  let d : ℝ → ℝ := fun s ↦ √2 * ω * Real.cos (ω * s)
  have hj : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
  have hω : ω ≠ 0 := mul_ne_zero hj.ne' Real.pi_ne_zero
  have hfn : bridgeEigenfun j = fun x : ℝ ↦ √2 * Real.sin (ω * (x - 0)) := by
    ext x; simp [ω, mul_assoc]
  have hdf : d = fun x : ℝ ↦ √2 * ω * Real.cos (ω * (x - 0)) := by ext x; simp [d]
  refine ⟨d, hω, by rw [bridgeEigenvalue_def]; dsimp [ω]; ring, by simp,
    by simp [Real.sin_nat_mul_pi], ?_,
    fun s ↦ hfn ▸ hdf ▸ (hasDerivAt_sin_mode √2 ω 0 s).1,
    fun s ↦ hfn ▸ hdf ▸ (hasDerivAt_sin_mode √2 ω 0 s).2⟩
  dsimp [d, ω]
  rw [mul_one, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, cos_nat_mul_pi_sq]
  ring

private lemma detrended_odd_mode_deriv (n : ℕ+) :
    let ω := 2 * (n : ℝ) * π
    ∃ d : ℝ → ℝ, ω ≠ 0 ∧ ω ^ 2 = detrendedEigenvalue (oddPNat n) ∧
      detrendedEigenfun (oddPNat n) 0 = √2 ∧ detrendedEigenfun (oddPNat n) 1 = √2 ∧
      d 0 = 0 ∧ d 1 = 0 ∧
      (∀ s : ℝ, HasDerivAt (detrendedEigenfun (oddPNat n)) (d s) s) ∧
      (∀ s : ℝ, HasDerivAt d (-ω ^ 2 * detrendedEigenfun (oddPNat n) s) s) := by
  intro ω
  let d : ℝ → ℝ := fun s ↦ -√2 * ω * Real.sin (ω * s)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hω : ω ≠ 0 := by dsimp [ω]; positivity
  have hfn : detrendedEigenfun (oddPNat n) = fun x : ℝ ↦ √2 * Real.cos (ω * x) := by
    ext x; rw [detrendedEigenfun_oddPNat]
  have h2n : ω * 1 = ((2 * (n : ℕ) : ℕ) : ℝ) * π := by push_cast; dsimp [ω]; ring
  have hcos1 : Real.cos (ω * 1) = 1 := by
    rw [show ω * 1 = 2 * ((n : ℝ) * π) by dsimp [ω]; ring, Real.cos_two_mul, cos_nat_mul_pi_sq]
    norm_num
  refine ⟨d, hω, by rw [detrendedEigenvalue_oddPNat]; dsimp [ω]; ring,
    by rw [detrendedEigenfun_oddPNat]; simp,
    by rw [hfn]; dsimp; rw [hcos1, mul_one],
    by simp [d],
    by dsimp [d]; rw [h2n, Real.sin_nat_mul_pi, mul_zero],
    fun s ↦ hfn ▸ (hasDerivAt_cos_mode √2 ω s).1,
    fun s ↦ hfn ▸ (hasDerivAt_cos_mode √2 ω s).2⟩

private lemma detrended_even_mode_deriv (n : ℕ+) :
    let z := besselRoot32 n
    let c := (-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n))
    let ω := 2 * z
    ∃ d : ℝ → ℝ, ω ≠ 0 ∧ ω ^ 2 = detrendedEigenvalue (evenPNat n) ∧ c ^ 2 * (Real.sin z) ^ 2 = 2 ∧
      detrendedEigenfun (evenPNat n) 1 = c * Real.sin z ∧
      detrendedEigenfun (evenPNat n) 0 = -(c * Real.sin z) ∧
      d 1 = 2 * c * Real.sin z ∧ d 0 = 2 * c * Real.sin z ∧
      (∀ s : ℝ, HasDerivAt (detrendedEigenfun (evenPNat n)) (d s) s) ∧
      (∀ s : ℝ, HasDerivAt d (-ω ^ 2 * detrendedEigenfun (evenPNat n) s) s) := by
  intro z c ω
  let d : ℝ → ℝ := fun s ↦ c * ω * Real.cos (ω * (s - 1 / 2))
  have hz : 0 < z := besselRoot32_pos n
  have hω : ω ≠ 0 := by dsimp [ω]; linarith
  have hfn : detrendedEigenfun (evenPNat n) = fun x : ℝ ↦ c * Real.sin (ω * (x - 1 / 2)) := by
    ext x; exact detrendedEigenfun_evenPNat n x
  have hneg1 : ((-1 : ℝ) ^ ((n : ℕ) + 1)) ^ 2 = 1 := by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨(n : ℕ) + 1, by ring⟩
  have hcsq : c ^ 2 * (Real.sin z) ^ 2 = 2 := by
    dsimp [c, z]
    have hnn := (detrendedNormFactor_evenPNat_pos n).le
    have hsin : Real.sin (besselRoot32 n) ≠ 0 := sin_besselRoot32_ne_zero n
    rw [mul_pow, hneg1, one_mul, Real.sq_sqrt hnn, detrendedNormFactor_evenPNat,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hsin]
  have h1 : ω * (1 - 1 / 2) = z := by dsimp [ω]; ring
  have h0 : ω * (0 - 1 / 2) = -z := by dsimp [ω]; ring
  have hd1 : d 1 = 2 * c * Real.sin z := by
    dsimp [d]; rw [h1]; dsimp [ω, z]
    linear_combination -2 * c * sin_besselRoot32_eq n
  have hd0 : d 0 = 2 * c * Real.sin z := by
    dsimp [d]; rw [h0, Real.cos_neg]; dsimp [ω, z]
    linear_combination -2 * c * sin_besselRoot32_eq n
  refine ⟨d, hω, by rw [detrendedEigenvalue_evenPNat]; dsimp [ω, z]; ring, hcsq,
    by rw [hfn]; dsimp; rw [h1],
    by rw [hfn]; dsimp; rw [h0, Real.sin_neg]; ring,
    hd1, hd0,
    fun s ↦ hfn ▸ (hasDerivAt_sin_mode c ω (1 / 2) s).1,
    fun s ↦ hfn ▸ (hasDerivAt_sin_mode c ω (1 / 2) s).2⟩

/-- `L²([0, 1])` orthonormality of the standard Wiener eigenfunctions `wienerEigenfunMap`. -/
theorem orthonormal_wienerEigenfunMap :
    Orthonormal ℝ (fun j : ℕ+ ↦
      (wienerEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) := by
  refine orthonormal_toLp_Icc_of_intervalIntegral wienerEigenfunMap wienerEigenfun
    wienerEigenfunMap_apply (fun j ↦ ?_) (fun {i j} hij ↦ ?_)
  · obtain ⟨d, hω, _, hh0, hd1, hh, hd⟩ := wiener_mode_deriv j
    rw [integral_harmonic_sq_eq hω hh hd, wienerEigenfun_one_sq, hh0, hd1]
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero, mul_comm _ (2 : ℝ)]
    exact div_self (mul_ne_zero two_ne_zero (pow_ne_zero 2 hω))
  · obtain ⟨di, _, _, hhi0, hdi1, hhi, hdi⟩ := wiener_mode_deriv i
    obtain ⟨dj, _, _, hhj0, hdj1, hhj, hdj⟩ := wiener_mode_deriv j
    have hne : (((i : ℝ) - 1 / 2) * π) ^ 2 ≠ (((j : ℝ) - 1 / 2) * π) ^ 2 := by
      intro heq
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt i.pos)
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt j.pos)
      have hpos_i : 0 < ((i : ℝ) - 1 / 2) * π := mul_pos (by linarith) Real.pi_pos
      have hpos_j : 0 < ((j : ℝ) - 1 / 2) * π := mul_pos (by linarith) Real.pi_pos
      have heq' : ((i : ℝ) - 1 / 2) * π = ((j : ℝ) - 1 / 2) * π := by
        nlinarith [sq_nonneg (((i : ℝ) - 1 / 2) * π - ((j : ℝ) - 1 / 2) * π)]
      have hcast : (i : ℝ) = (j : ℝ) := by
        have := mul_right_cancel₀ Real.pi_ne_zero heq'; linarith
      exact hij (Subtype.ext (Nat.cast_injective hcast))
    rw [integral_harmonic_mul_eq hne hhi hdi hhj hdj, hdi1, hdj1, hhi0, hhj0]
    ring

private lemma pnat_mul_pi_sq_ne {i j : ℕ+} (hij : i ≠ j) :
    ((i : ℝ) * π) ^ 2 ≠ ((j : ℝ) * π) ^ 2 := fun heq ↦ by
  have hi : 0 < (i : ℝ) * π := mul_pos (Nat.cast_pos.mpr i.pos) Real.pi_pos
  have hj : 0 < (j : ℝ) * π := mul_pos (Nat.cast_pos.mpr j.pos) Real.pi_pos
  exact hij (PNat.eq (Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero (by nlinarith))))

/-- `L²([0, 1])` orthonormality of the demeaned Wiener eigenfunctions `demeanedEigenfunMap`. -/
theorem orthonormal_demeanedEigenfunMap :
    Orthonormal ℝ (fun j : ℕ+ ↦
      (demeanedEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) := by
  refine orthonormal_toLp_Icc_of_intervalIntegral demeanedEigenfunMap demeanedEigenfun
    demeanedEigenfunMap_apply (fun j ↦ ?_) (fun {i j} hij ↦ ?_)
  · obtain ⟨d, hω, _, _, hd0, hd1, hh, hd⟩ := demeaned_mode_deriv j
    rw [integral_harmonic_sq_eq hω hh hd, demeanedEigenfun_one_sq, hd0, hd1]
    field_simp [hω]; ring
  · obtain ⟨di, _, _, _, hdi0, hdi1, hhi, hdi⟩ := demeaned_mode_deriv i
    obtain ⟨dj, _, _, _, hdj0, hdj1, hhj, hdj⟩ := demeaned_mode_deriv j
    rw [integral_harmonic_mul_eq (pnat_mul_pi_sq_ne hij) hhi hdi hhj hdj, hdi1, hdj1, hdi0, hdj0]
    ring

private lemma detrendedEigenvalue_odd_ne_even (m n : ℕ+) :
    detrendedEigenvalue (oddPNat m) ≠ detrendedEigenvalue (evenPNat n) := fun hij ↦ by
  rw [detrendedEigenvalue_oddPNat, detrendedEigenvalue_evenPNat] at hij
  have hm : 0 < (m : ℝ) * π := mul_pos (Nat.cast_pos.mpr m.pos) Real.pi_pos
  have hz : 0 < besselRoot32 n := besselRoot32_pos n
  have hsq : (besselRoot32 n) ^ 2 = ((m : ℝ) * π) ^ 2 := by linear_combination -hij / 4
  have heq : besselRoot32 n = (m : ℝ) * π := by nlinarith
  exact sin_besselRoot32_ne_zero n (by rw [heq, Real.sin_nat_mul_pi])

private lemma detrendedEigenvalue_injective : Function.Injective detrendedEigenvalue := by
  intro i j hij
  obtain ⟨m | m, rfl⟩ := pnatOddEvenEquiv.surjective i <;>
    obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
  · simp only [pnatOddEvenEquiv_inl] at hij ⊢
    by_contra hmn
    have hne := pnat_mul_pi_sq_ne (fun h : m = n ↦ hmn (congrArg oddPNat h))
    rw [detrendedEigenvalue_oddPNat, detrendedEigenvalue_oddPNat] at hij
    exact hne (by linear_combination hij / 4)
  · simp only [pnatOddEvenEquiv_inl, pnatOddEvenEquiv_inr] at hij
    exact False.elim (detrendedEigenvalue_odd_ne_even m n hij)
  · simp only [pnatOddEvenEquiv_inl, pnatOddEvenEquiv_inr] at hij
    exact False.elim (detrendedEigenvalue_odd_ne_even n m hij.symm)
  · simp only [pnatOddEvenEquiv_inr, detrendedEigenvalue_evenPNat] at hij
    have hm := besselRoot32_pos m
    have hn := besselRoot32_pos n
    rw [strictMono_besselRoot32.injective (by nlinarith : besselRoot32 m = besselRoot32 n)]

private lemma integral_detrended_odd_mul_even (m n : ℕ+) :
    ∫ s in (0 : ℝ)..1, detrendedEigenfun (oddPNat m) s * detrendedEigenfun (evenPNat n) s = 0 := by
  have hlam := detrendedEigenvalue_odd_ne_even m n
  obtain ⟨dm, _, heqm, hhm0, hhm1, hdm0, hdm1, hhm, hdm⟩ := detrended_odd_mode_deriv m
  obtain ⟨dn, _, heqn, _, _, _, hdn1, hdn0, hhn, hdn⟩ := detrended_even_mode_deriv n
  rw [integral_harmonic_mul_eq (by rwa [heqm, heqn]) hhm hdm hhn hdn, hhm1, hhm0, hdm1, hdm0,
    hdn1, hdn0]
  ring

/-- `L²([0, 1])` orthonormality of the detrended Wiener eigenfunctions `detrendedEigenfunMap`. -/
theorem orthonormal_detrendedEigenfunMap :
    Orthonormal ℝ (fun j : ℕ+ ↦
      (detrendedEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) := by
  refine orthonormal_toLp_Icc_of_intervalIntegral detrendedEigenfunMap detrendedEigenfun
    detrendedEigenfunMap_apply (fun j ↦ ?_) (fun {i j} hij ↦ ?_)
  · obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
    · rw [pnatOddEvenEquiv_inl]
      obtain ⟨d, hω, _, _, hh1, hd0, hd1, hh, hd⟩ := detrended_odd_mode_deriv n
      rw [integral_harmonic_sq_eq hω hh hd, hh1, Real.sq_sqrt zero_le_two, hd0, hd1]
      field_simp [hω]; ring
    · rw [pnatOddEvenEquiv_inr]
      let c : ℝ := (-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n))
      obtain ⟨d, hω, _, hcsq, hh1, hh0, hd1, hd0, hh, hd⟩ := detrended_even_mode_deriv n
      rw [integral_harmonic_sq_eq hω hh hd, hh1, hh0, hd1, hd0]
      have hc : (-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n)) = c := rfl
      have hnum : (2 * besselRoot32 n) ^ 2 * (c * Real.sin (besselRoot32 n)) ^ 2 +
          (2 * c * Real.sin (besselRoot32 n)) ^ 2 -
          c * Real.sin (besselRoot32 n) * (2 * c * Real.sin (besselRoot32 n)) +
          -(c * Real.sin (besselRoot32 n)) * (2 * c * Real.sin (besselRoot32 n)) =
          2 * (2 * besselRoot32 n) ^ 2 := by
        linear_combination (2 * besselRoot32 n) ^ 2 * hcsq
      simp_rw [hc]; rw [hnum]
      exact div_self (mul_ne_zero two_ne_zero (pow_ne_zero 2 hω))
  · have hlam_ne : detrendedEigenvalue i ≠ detrendedEigenvalue j := fun h ↦
      hij (detrendedEigenvalue_injective h)
    obtain ⟨m | m, rfl⟩ := pnatOddEvenEquiv.surjective i <;>
      obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
    · simp only [pnatOddEvenEquiv_inl] at hlam_ne ⊢
      obtain ⟨dm, _, heqm, _, _, hdm0, hdm1, hhm, hdm⟩ := detrended_odd_mode_deriv m
      obtain ⟨dn, _, heqn, _, _, hdn0, hdn1, hhn, hdn⟩ := detrended_odd_mode_deriv n
      rw [integral_harmonic_mul_eq (by rwa [heqm, heqn]) hhm hdm hhn hdn, hdm1, hdn1, hdm0, hdn0]
      ring
    · simpa only [pnatOddEvenEquiv_inl, pnatOddEvenEquiv_inr] using
        integral_detrended_odd_mul_even m n
    · simp only [pnatOddEvenEquiv_inl, pnatOddEvenEquiv_inr]
      simpa only [mul_comm (detrendedEigenfun (evenPNat m) _)] using
        integral_detrended_odd_mul_even n m
    · simp only [pnatOddEvenEquiv_inr] at hlam_ne ⊢
      obtain ⟨dm, _, heqm, _, hhm1, hhm0, hdm1, hdm0, hhm, hdm⟩ := detrended_even_mode_deriv m
      obtain ⟨dn, _, heqn, _, hhn1, hhn0, hdn1, hdn0, hhn, hdn⟩ := detrended_even_mode_deriv n
      rw [integral_harmonic_mul_eq (by rwa [heqm, heqn]) hhm hdm hhn hdn, hhm1, hhm0, hdm1, hdm0,
        hhn1, hhn0, hdn1, hdn0]
      ring

/-- `L²([0, 1])` orthonormality of the Brownian bridge eigenfunctions `bridgeEigenfunMap`. -/
theorem orthonormal_bridgeEigenfunMap :
    Orthonormal ℝ (fun j : ℕ+ ↦
      (bridgeEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) := by
  refine orthonormal_toLp_Icc_of_intervalIntegral bridgeEigenfunMap bridgeEigenfun
    bridgeEigenfunMap_apply (fun j ↦ ?_) (fun {i j} hij ↦ ?_)
  · obtain ⟨d, hω, _, hh0, hh1, hd1sq, hh, hd⟩ := bridge_mode_deriv j
    rw [integral_harmonic_sq_eq hω hh hd, hh0, hh1, hd1sq]
    field_simp [hω]; ring
  · obtain ⟨di, _, _, hhi0, hhi1, _, hhi, hdi⟩ := bridge_mode_deriv i
    obtain ⟨dj, _, _, hhj0, hhj1, _, hhj, hdj⟩ := bridge_mode_deriv j
    rw [integral_harmonic_mul_eq (pnat_mul_pi_sq_ne hij) hhi hdi hhj hdj, hhi1, hhj1, hhi0, hhj0]
    ring

/-- Mean-zero orthogonality `∫₀¹ f_j^μ(s) ds = 0` for every demeaned Wiener eigenmode. -/
theorem integral_demeanedEigenfun (j : ℕ+) : ∫ s in (0 : ℝ)..1, demeanedEigenfun j s = 0 := by
  obtain ⟨d, hω, _, _, hd0, hd1, hh, hd⟩ := demeaned_mode_deriv j
  rw [integral_harmonic_eq hω hh hd, hd0, hd1, sub_self, zero_div]

/-- Mean-zero orthogonality `∫₀¹ f_j^τ(s) ds = 0` for every detrended Wiener eigenmode. -/
theorem integral_detrendedEigenfun (j : ℕ+) : ∫ s in (0 : ℝ)..1, detrendedEigenfun j s = 0 := by
  obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
  · rw [pnatOddEvenEquiv_inl]
    obtain ⟨d, hω, _, _, _, hd0, hd1, hh, hd⟩ := detrended_odd_mode_deriv n
    rw [integral_harmonic_eq hω hh hd, hd0, hd1, sub_self, zero_div]
  · rw [pnatOddEvenEquiv_inr]
    obtain ⟨d, hω, _, _, _, _, hd1, hd0, hh, hd⟩ := detrended_even_mode_deriv n
    rw [integral_harmonic_eq hω hh hd, hd0, hd1, sub_self, zero_div]

/-- Linear-trend orthogonality `∫₀¹ s f_j^τ(s) ds = 0` for every detrended Wiener eigenmode. -/
theorem integral_mul_detrendedEigenfun (j : ℕ+) :
    ∫ s in (0 : ℝ)..1, s * detrendedEigenfun j s = 0 := by
  obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
  · rw [pnatOddEvenEquiv_inl]
    obtain ⟨d, hω, _, hh0, hh1, _, hd1, hh, hd⟩ := detrended_odd_mode_deriv n
    rw [integral_mul_harmonic_eq hω hh hd, hh1, hh0, hd1]
    ring
  · rw [pnatOddEvenEquiv_inr]
    obtain ⟨d, hω, _, _, hh1, hh0, hd1, _, hh, hd⟩ := detrended_even_mode_deriv n
    rw [integral_mul_harmonic_eq hω hh hd, hh1, hh0, hd1]
    ring

end OrthonormalityAndTrend

/-! ### `minIntegral` calculus, mode evaluations, and harmonic ODE uniqueness on `[0, 1]` -/

section MinIntegralAndODE

/-- Standard Wiener integral transform `minIntegral f t = ∫₀¹ min(s, t) f(s) ds`. -/
def minIntegral (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, min s t * f s

/-- Definitional unfolding of `minIntegral`. -/
theorem minIntegral_def (f : ℝ → ℝ) (t : ℝ) :
    minIntegral f t = ∫ s in (0 : ℝ)..1, min s t * f s := by rfl

@[simp, grind =]
theorem minIntegral_zero (f : ℝ → ℝ) : minIntegral f 0 = 0 := by
  rw [minIntegral_def]
  have h0 : ∫ s in (0 : ℝ)..1, min s 0 * f s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [min_eq_right hs.1, zero_mul]
  rw [h0, intervalIntegral.integral_zero]

/-- Decomposition `minIntegral f t = ∫₀ᵗ s f(s) ds + t ∫ₜ¹ f(s) ds` for `f` continuous on `[0, 1]`
and `t ∈ [0, 1]`. -/
theorem minIntegral_eq_add {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    minIntegral f t = (∫ s in (0 : ℝ)..t, s * f s) + t * (∫ s in t..1, f s) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ min s t * f s) (Icc 0 1) :=
    (continuous_id.min continuous_const).continuousOn.mul hf
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ min s t * f s) volume 0 t :=
    (hcont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ min s t * f s) volume t 1 :=
    (hcont.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)).intervalIntegrable
  rw [minIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 : (∫ s in (0 : ℝ)..t, min s t * f s) = ∫ s in (0 : ℝ)..t, s * f s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [min_eq_left hs.2]
  have h2 : (∫ s in t..1, min s t * f s) = t * ∫ s in t..1, f s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs; rw [min_eq_right hs.1]
  rw [h1, h2]

private lemma continuous_clamp_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Continuous (fun x : ℝ ↦ f (max 0 (min 1 x))) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma hasDerivWithinAt_integral_from_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Set.Icc 0 1) t := by
  let g : ℝ → ℝ := fun x ↦ f (max 0 (min 1 x))
  have hg : Continuous g := continuous_clamp_Icc hf
  have hd : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have heq : ∀ u ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..u, f s = ∫ s in (0 : ℝ)..u, g s := fun u hu ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hu.1] at hs
      simp [g, min_eq_right (hs.2.trans hu.2), max_eq_right hs.1]
  have hgt : g t = f t := by simp [g, min_eq_right ht.2, max_eq_right ht.1]
  exact hgt ▸ hd.hasDerivWithinAt.congr heq (heq t ht)

/-- Fundamental theorem of calculus at the lower endpoint on `[0, 1]`: for `f` continuous on
`[0, 1]` and `t ∈ [0, 1]`, `u ↦ ∫ᵤ¹ f(s) ds` has derivative `-f(t)` within `[0, 1]` at `t`. -/
theorem hasDerivWithinAt_integral_to_one {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun u ↦ ∫ s in u..1, f s) (-f t) (Set.Icc 0 1) t := by
  have hd := (hasDerivWithinAt_integral_from_zero hf ht).const_sub (∫ s in (0 : ℝ)..1, f s)
  have heq : ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ s in u..1, f s = (∫ s in (0 : ℝ)..1, f s) - ∫ s in (0 : ℝ)..u, f s := fun u hu ↦ by
    have hi1 : IntervalIntegrable f volume 0 u :=
      (hf.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
    have hi2 : IntervalIntegrable f volume u 1 :=
      (hf.mono (by rw [uIcc_of_le hu.2]; exact Icc_subset_Icc_left hu.1)).intervalIntegrable
    rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact hd.congr heq (heq t ht)

/-- Derivative of `minIntegral f` within `[0, 1]`: `(d / dt) (minIntegral f t) = ∫ₜ¹ f(s) ds` for
`f` continuous on `[0, 1]` and `t ∈ [0, 1]`. -/
theorem hasDerivWithinAt_minIntegral {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivWithinAt (minIntegral f) (∫ s in t..1, f s) (Set.Icc 0 1) t := by
  have hd1 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, s * f s) (t * f t) (Icc 0 1) t :=
    hasDerivWithinAt_integral_from_zero (f := fun s ↦ s * f s) (continuousOn_id.mul hf) ht
  have hd2 : HasDerivWithinAt (fun u ↦ u * ∫ s in u..1, f s)
      (1 * (∫ s in t..1, f s) + t * (-f t)) (Icc 0 1) t :=
    (hasDerivAt_id' t).hasDerivWithinAt.mul (hasDerivWithinAt_integral_to_one hf ht)
  have hd : HasDerivWithinAt (fun u ↦ (∫ s in (0 : ℝ)..u, s * f s) + u * ∫ s in u..1, f s)
      (∫ s in t..1, f s) (Icc 0 1) t := (hd1.add hd2).congr_deriv (by ring)
  exact hd.congr (fun u hu ↦ minIntegral_eq_add hf hu) (minIntegral_eq_add hf ht)

private lemma intervalIntegral_swap_unit {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, K u s) =
      ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..1, K u s) := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  let G : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun p ↦ K p.1.1 p.2.1, hK.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun p ↦ ⟨p.1.2, p.2.2⟩⟩
  have hint : Integrable G (μ.prod μ) :=
    G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun (u s : Set.Icc (0 : ℝ) 1) ↦ G (u, s)) hint
  have hlhs := integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (g := fun u : Set.Icc (0 : ℝ) 1 ↦ ∫ s : Set.Icc (0 : ℝ) 1, G (u, s) ∂μ)
    (g' := fun u ↦ ∫ s in (0 : ℝ)..1, K u s) fun u ↦
      integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun _ ↦ rfl
  have hrhs := integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
    (g := fun s : Set.Icc (0 : ℝ) 1 ↦ ∫ u : Set.Icc (0 : ℝ) 1, G (u, s) ∂μ)
    (g' := fun s ↦ ∫ u in (0 : ℝ)..1, K u s) fun s ↦
      integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun _ ↦ rfl
  rwa [hlhs, hrhs] at hswap

private lemma integral_min_right {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..1, min s u = s - s ^ 2 / 2 := by
  have heq : ∫ u in (0 : ℝ)..1, min s u = minIntegral (fun _ ↦ 1) s :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [min_comm, mul_one]
  rw [heq, minIntegral_eq_add continuousOn_const hs]
  simp only [mul_one, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_mul_min_right {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in (0 : ℝ)..1, u * min s u = s / 2 - s ^ 3 / 6 := by
  have heq : ∫ u in (0 : ℝ)..1, u * min s u = minIntegral id s :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [id_eq, min_comm, mul_comm]
  rw [heq, minIntegral_eq_add continuousOn_id hs]
  simp only [id_eq, ← sq, integral_pow, integral_id]; ring

/-- Fubini identity `∫₀¹ minIntegral f u du = ∫₀¹ (s - s² / 2) f(s) ds` for continuous `f` on
`[0, 1]`. -/
theorem integral_minIntegral {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∫ u in (0 : ℝ)..1, minIntegral f u = ∫ s in (0 : ℝ)..1, (s - s ^ 2 / 2) * f s := by
  have hK : ContinuousOn (fun p : ℝ × ℝ ↦ min p.2 p.1 * f p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuous_snd.min continuous_fst).continuousOn.mul
      (hf.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
  rw [show (fun u ↦ minIntegral f u) = fun u ↦ ∫ s in (0 : ℝ)..1, min s u * f s from rfl,
    intervalIntegral_swap_unit hK]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [intervalIntegral.integral_mul_const, integral_min_right hs]

/-- First-moment Fubini identity `∫₀¹ u minIntegral f u du = ∫₀¹ (s / 2 - s³ / 6) f(s) ds` for
continuous `f` on `[0, 1]`. -/
theorem integral_mul_minIntegral {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∫ u in (0 : ℝ)..1, u * minIntegral f u = ∫ s in (0 : ℝ)..1, (s / 2 - s ^ 3 / 6) * f s := by
  have hcongr : (∫ u in (0 : ℝ)..1, u * minIntegral f u) =
      ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (u * min s u) * f s :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [minIntegral_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hK : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 * min p.2 p.1) * f p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuous_fst.mul (continuous_snd.min continuous_fst)).continuousOn.mul
      (hf.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
  rw [hcongr, intervalIntegral_swap_unit hK]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [intervalIntegral.integral_mul_const, integral_mul_min_right hs]

private lemma minIntegral_harmonic_eq {h d : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hh : ∀ s : ℝ, HasDerivAt h (d s) s) (hd : ∀ s : ℝ, HasDerivAt d (-ω ^ 2 * h s) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    minIntegral h t = (h t - h 0 - t * d 1) / ω ^ 2 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun s ↦ (hh s).continuousAt
  rw [minIntegral_eq_add hc.continuousOn ht, integral_mul_harmonic_eq hω hh hd 0 t,
    integral_harmonic_eq hω hh hd t 1]
  field_simp [hω]; ring

/-- Exact Fredholm identity `minIntegral (wienerEigenfun j) t = wienerEigenfun j t / λ_j` on
`[0, 1]`. -/
theorem minIntegral_wienerEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    minIntegral (wienerEigenfun j) t = wienerEigenfun j t / wienerEigenvalue j := by
  obtain ⟨d, hω, heq, hh0, hd1, hh, hd⟩ := wiener_mode_deriv j
  rw [minIntegral_harmonic_eq hω hh hd ht, heq, hh0, hd1]
  ring

/-- `minIntegral` action on demeaned Wiener eigenmodes:
`minIntegral f_j^μ t = f_j^μ(t) / λ_j^μ - √2 / λ_j^μ` on `[0, 1]`. -/
theorem minIntegral_demeanedEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    minIntegral (demeanedEigenfun j) t =
      demeanedEigenfun j t / demeanedEigenvalue j - √2 / demeanedEigenvalue j := by
  obtain ⟨d, hω, heq, hh0, _, hd1, hh, hd⟩ := demeaned_mode_deriv j
  rw [minIntegral_harmonic_eq hω hh hd ht, heq, hh0, hd1]
  ring

/-- `minIntegral` action on odd-index detrended Wiener eigenmodes on `[0, 1]`. -/
theorem minIntegral_detrendedEigenfun_oddPNat (n : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    minIntegral (detrendedEigenfun (oddPNat n)) t =
      detrendedEigenfun (oddPNat n) t / detrendedEigenvalue (oddPNat n) -
        √2 / detrendedEigenvalue (oddPNat n) := by
  obtain ⟨d, hω, heq, hh0, _, _, hd1, hh, hd⟩ := detrended_odd_mode_deriv n
  rw [minIntegral_harmonic_eq hω hh hd ht, heq, hh0, hd1]
  ring

/-- `minIntegral` action on even-index detrended Wiener eigenmodes on `[0, 1]`. -/
theorem minIntegral_detrendedEigenfun_evenPNat (n : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    minIntegral (detrendedEigenfun (evenPNat n)) t =
      detrendedEigenfun (evenPNat n) t / detrendedEigenvalue (evenPNat n) -
        detrendedEigenfun (evenPNat n) 0 / detrendedEigenvalue (evenPNat n) -
        ((-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n)) *
          (2 * Real.sin (besselRoot32 n)) / detrendedEigenvalue (evenPNat n)) * t := by
  obtain ⟨d, hω, heq, _, _, _, hd1, _, hh, hd⟩ := detrended_even_mode_deriv n
  rw [minIntegral_harmonic_eq hω hh hd ht, heq, hd1]
  ring

/-- For every `j : ℕ+`, `minIntegral (detrendedEigenfun j)` differs from
`detrendedEigenfun j / detrendedEigenvalue j` on `[0, 1]` by an affine trend `a + b * t`. -/
theorem exists_affine_minIntegral_detrendedEigenfun (j : ℕ+) :
    ∃ a b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      minIntegral (detrendedEigenfun j) t =
        detrendedEigenfun j t / detrendedEigenvalue j + a + b * t := by
  obtain ⟨n | n, rfl⟩ := pnatOddEvenEquiv.surjective j
  · rw [pnatOddEvenEquiv_inl]
    refine ⟨-(√2 / detrendedEigenvalue (oddPNat n)), 0, fun t ht ↦ ?_⟩
    rw [minIntegral_detrendedEigenfun_oddPNat n ht]; ring
  · rw [pnatOddEvenEquiv_inr]
    refine ⟨-(detrendedEigenfun (evenPNat n) 0 / detrendedEigenvalue (evenPNat n)),
      -((-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n)) *
        (2 * Real.sin (besselRoot32 n)) / detrendedEigenvalue (evenPNat n)), fun t ht ↦ ?_⟩
    rw [minIntegral_detrendedEigenfun_evenPNat n ht]; ring

/-- Exact Fredholm identity for the Brownian bridge kernel `(min s t - s * t)` on `[0, 1]`:
`minIntegral (bridgeEigenfun j) t - t * ∫₀¹ s * bridgeEigenfun j s ds = bridgeEigenfun j t / λ_j`.
-/
theorem minIntegral_bridgeEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    minIntegral (bridgeEigenfun j) t - t * (∫ s in (0 : ℝ)..1, s * bridgeEigenfun j s) =
      bridgeEigenfun j t / bridgeEigenvalue j := by
  obtain ⟨d, hω, heq, hh0, hh1, _, hh, hd⟩ := bridge_mode_deriv j
  rw [minIntegral_harmonic_eq hω hh hd ht, integral_mul_harmonic_eq hω hh hd 0 1, heq, hh0, hh1]
  ring

/-- **Harmonic ODE uniqueness on `Set.Icc (0 : ℝ) 1`**: any pair `(g, g')` on `[0, 1]` satisfying
`g' = dg / dt` and `dg' / dt = -ω² g` within `[0, 1]` (`ω ≠ 0`) has the unique centered harmonic
representation `g(t) = A cos(ω (t - 1 / 2)) + B sin(ω (t - 1 / 2))`. -/
theorem eq_cos_add_sin_of_hasDerivWithinAt_Icc {g g' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t)
    (hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g' (-ω ^ 2 * g t) (Set.Icc 0 1) t) :
    ∃ A B : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g t = A * Real.cos (ω * (t - 1 / 2)) + B * Real.sin (ω * (t - 1 / 2))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g' t = -ω * A * Real.sin (ω * (t - 1 / 2)) + ω * B * Real.cos (ω * (t - 1 / 2))) := by
  let A : ℝ := g (1 / 2)
  let B : ℝ := g' (1 / 2) / ω
  let p : ℝ → ℝ := fun t ↦ A * Real.cos (ω * (t - 1 / 2)) + B * Real.sin (ω * (t - 1 / 2))
  let p' : ℝ → ℝ := fun t ↦
    -ω * A * Real.sin (ω * (t - 1 / 2)) + ω * B * Real.cos (ω * (t - 1 / 2))
  have hp : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ ω * (s - 1 / 2)) ω t :=
      (((hasDerivAt_id t).sub_const (1 / 2)).const_mul ω).congr_deriv (by ring)
    exact (((Real.hasDerivAt_cos _).comp t hu).const_mul A |>.add
      (((Real.hasDerivAt_sin _).comp t hu).const_mul B)).congr_deriv (by dsimp [p']; ring)
  have hp' : ∀ t : ℝ, HasDerivAt p' (-ω ^ 2 * p t) t := fun t ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ ω * (s - 1 / 2)) ω t :=
      (((hasDerivAt_id t).sub_const (1 / 2)).const_mul ω).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sin _).comp t hu).const_mul (-ω * A) |>.add
      (((Real.hasDerivAt_cos _).comp t hu).const_mul (ω * B))).congr_deriv (by dsimp [p]; ring)
  let r : ℝ → ℝ := fun t ↦ g t - p t
  let r' : ℝ → ℝ := fun t ↦ g' t - p' t
  let E : ℝ → ℝ := fun t ↦ ω ^ 2 * (r t) ^ 2 + (r' t) ^ 2
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt E 0 (Icc 0 1) t := fun t ht ↦ by
    have hr : HasDerivWithinAt r (r' t) (Icc 0 1) t := (hg t ht).sub (hp t).hasDerivWithinAt
    have hr' : HasDerivWithinAt r' (-ω ^ 2 * r t) (Icc 0 1) t :=
      ((hg' t ht).sub (hp' t).hasDerivWithinAt).congr_deriv (by dsimp [r]; ring)
    refine (((hr.pow 2).const_mul (ω ^ 2)).add (hr'.pow 2)).congr_deriv ?_
    dsimp [r, r']; ring
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hE_half : E (1 / 2) = 0 := by
    have hr0 : r (1 / 2) = 0 := by
      dsimp [r, p, A]; rw [sub_self, mul_zero, Real.cos_zero, Real.sin_zero]; ring
    have hr'0 : r' (1 / 2) = 0 := by
      dsimp [r', p', B]
      rw [sub_self, mul_zero, Real.sin_zero, Real.cos_zero]
      field_simp [hω]; ring
    dsimp [E]; rw [hr0, hr'0]; ring
  have hE_eq : ∀ t ∈ Icc (0 : ℝ) 1, E t = 0 := fun t ht ↦ by
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
      (fun s hs ↦ (hE s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hE s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      ht hhalf
    exact hc.trans hE_half
  refine ⟨A, B, fun t ht ↦ sub_eq_zero.mp ?_, fun t ht ↦ sub_eq_zero.mp ?_⟩
  · have h0 := hE_eq t ht
    have hωr : (ω * r t) ^ 2 = 0 := by
      dsimp [E] at h0; nlinarith [sq_nonneg (r' t), sq_nonneg (ω * r t)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hωr)).resolve_left hω
  · have h0 := hE_eq t ht
    have hr'sq : (r' t) ^ 2 = 0 := by
      dsimp [E] at h0; nlinarith [sq_nonneg (r' t), sq_nonneg (ω * r t)]
    exact sq_eq_zero_iff.mp hr'sq

end MinIntegralAndODE

end Papers.arxiv_2103_13249
