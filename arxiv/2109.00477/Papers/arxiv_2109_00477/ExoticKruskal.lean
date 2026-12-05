module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2109_00477.EndPeriodicZTransform
public import Papers.arxiv_2109_00477.SpacetimeCurvature

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Exotic Kruskal Metric, Contour Reduction, and Spacetime Diagram Geometry

Formalization of the Exotic Kruskal spacetime obtained by applying the bilateral Z-transformation
to the Kruskal--Szekeres building block under radial complexification `r = z r₀` (`r₀ = 2 G M`):

* **Kruskal contour integrals and Laurent expansion** (`kruskalComplexConformalFactor`,
  `kruskalIntegrand`, `kruskalIntegrand_laurent_tsum`, `zTransform_exoticKruskalLaurentSeq`,
  `exoticKruskal_contour_ge_neg_one`, `exoticKruskal_contour_lt_neg_one`): Cauchy integral
  evaluation yielding
  `((16 G² M²) / (2 π i)) ∮ exp(-z) / z^(2 + n) dz = 16 G² M² (-1)^(1 + n) / (1 + n)!` for
  `n ≥ -1` and `0` for `n < -1`.
* **Smooth implicit Kruskal radius and exterior Kruskal--Szekeres coordinates**
  (`kruskalUnitRadius`, `kruskalImplicitRadius`, `kruskalT`, `kruskalR`,
  `kruskalT_sq_sub_kruskalR_sq`, `schwarzschildExteriorMetric`): construction and `C^∞` smoothness
  of `r(T, R) > 0` solving `T² - R² = (1 - r / (2 G M)) exp(r / (2 G M))` on `{T² - R² < 1}`,
  together with the exterior coordinate map and Lorentzian certification.
* **Exotic Kruskal `(T, R, θ, φ)` metric, signature alternation, and `4 → 2` reduction**
  (`exoticKruskalCoeff`, `exoticKruskalTRMetric`, `exoticKruskal_signature_odd_even`,
  `isLorentzianMetric_exoticKruskalTRMetric`, `exoticKruskalPastBilin`): Lorentzian signature
  `(3, 1)` on every Kruskal strip `n ≥ -1` (`T` timelike for odd `n`, `R` timelike for even `n`),
  rank-2 degenerate bilinear form with 2D kernel `Span{∂_T, ∂_R}` and positive-definite 2-sphere
  restriction on `Span{∂_θ, ∂_φ}` for `T < -1`, and spacetime diagram hyperbola theorems.
* **Exterior `(t, r)` pullback and comparison** (`kruskal_pullback_tt`, `kruskal_pullback_tr`,
  `kruskal_pullback_rr`, `exoticKruskalPullback_gtt`, `exoticKruskalPullback_grr`,
  `exoticKruskal_pullback_ne_paper_eq333`): exact calculus pullback along `(t, r) ↦ (T, R)` and
  comparison with the paper's displayed `(t, r)` formula.

All declarations in this module compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2109_00477.kruskalIntegrand`,
  `Papers.arxiv_2109_00477.exoticKruskal_contour_ge_neg_one`,
  `Papers.arxiv_2109_00477.exoticKruskal_contour_lt_neg_one`
* `Papers.arxiv_2109_00477.kruskalImplicitRadius`,
  `Papers.arxiv_2109_00477.kruskalT`, `Papers.arxiv_2109_00477.kruskalR`,
  `Papers.arxiv_2109_00477.kruskalT_sq_sub_kruskalR_sq`,
  `Papers.arxiv_2109_00477.schwarzschildExteriorMetric`
* `Papers.arxiv_2109_00477.exoticKruskalCoeff`,
  `Papers.arxiv_2109_00477.exoticKruskalTRMetric`,
  `Papers.arxiv_2109_00477.exoticKruskal_signature_odd_even`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_exoticKruskalTRMetric`,
  `Papers.arxiv_2109_00477.exoticKruskalPastBilin`,
  `Papers.arxiv_2109_00477.exoticKruskalTRDiag_eq_pastMatrix_of_lt_neg_one`,
  `Papers.arxiv_2109_00477.exoticKruskalStrip_subset_pastDomain`
* `Papers.arxiv_2109_00477.exoticKruskalPullback_gtt`,
  `Papers.arxiv_2109_00477.exoticKruskalPullback_grr`,
  `Papers.arxiv_2109_00477.exoticKruskal_pullback_ne_paper_eq333`

## Source correspondence

Corresponds to Section 6 (``, L300–337), ``
(L325–328), `` (L333), and Figure 1 (``)
in `MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`). In ``,
`exoticKruskalCoeff` is guarded by `-1 ≤ n` (vanishing for `n < -1`), `exoticKruskalTRMetric`
requires `n ≥ -1`, and for `n < -1` (`T < -1`) the diagonal reduces to `exoticKruskalPastMatrix`
(`exoticKruskalPastBilin` on `exoticKruskalPastDomain`).

## Source discrepancies

In `` (L333), pulling back `((16 G² m²) / b) (-dT² + dR²)` along the
exterior Kruskal--Szekeres transformation yields
`g_{tt} = (r exp(r / (2 G m)) / (G m b)) ((2 G m / r - 1) / 2)` and
`g_{rr} = -(r exp(r / (2 G m)) / (G m b)) ((1 / 2) (2 G m / r - 1)⁻¹)`, whereas L333 omits `1 / 2`
in `g_{tt}` and writes `(1 / 8) (32 m² r⁻¹ + 12 m + r)` in place of `1 / 2` in `g_{rr}` (proved
distinct in `exoticKruskal_pullback_ne_paper_eq333`).
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle Complex Filter LinearMap Manifold Metric Module Set TopologicalSpace
open scoped ContDiff Interval Manifold Matrix NNReal Real Topology

noncomputable section

/-! ### 1. Kruskal--Szekeres Complexification and Contour Integrals -/

section ContourIntegrals

/-- Complexified `(T, R)` conformal factor `(32 G³ M³ / r) exp(-r / (2 G M))` at `r = z (2 G M)`. -/
def kruskalComplexConformalFactor (G M : ℝ) (z : ℂ) : ℂ :=
  ((32 * G ^ 3 * M ^ 3 : ℂ) / (z * (2 * G * M : ℂ))) * Complex.exp (-z)

/-- Algebraic simplification of `kruskalComplexConformalFactor` for `G, M ≠ 0`. -/
theorem kruskalComplexConformalFactor_eq {G M : ℝ} (hG : G ≠ 0) (hM : M ≠ 0) (z : ℂ) :
    kruskalComplexConformalFactor G M z = (16 * G ^ 2 * M ^ 2 : ℂ) * (Complex.exp (-z) / z) := by
  have hG' : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  unfold kruskalComplexConformalFactor
  by_cases hz : z = 0
  · subst hz; simp
  · field_simp [hz, hG', hM']; ring

/-- The complex integrand `exp(-z) / z^(2 + n)` of the Exotic Kruskal inverse Z-transformation. -/
def kruskalIntegrand (n : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-z) / z ^ (2 + n)

/-- Unfolding lemma for `kruskalIntegrand`. -/
@[simp]
theorem kruskalIntegrand_def (n : ℤ) (z : ℂ) :
    kruskalIntegrand n z = Complex.exp (-z) / z ^ (2 + n) := by
  rfl

/-- Reduction of the Z-transformation kernel `z^(-n) g_z / z` to `kruskalIntegrand`. -/
theorem kruskalComplexConformalFactor_zpow_div_z {G M : ℝ} (hG : G ≠ 0) (hM : M ≠ 0)
    (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (-n) * kruskalComplexConformalFactor G M z / z =
      (16 * G ^ 2 * M ^ 2 : ℂ) * kruskalIntegrand n z := by
  rw [kruskalComplexConformalFactor_eq hG hM, kruskalIntegrand_def]
  have hzpow : z ^ (2 + n) = z * z * z ^ n := by
    rw [show (2 + n : ℤ) = 1 + 1 + n by ring, zpow_add₀ hz, zpow_add₀ hz, zpow_one]
  rw [hzpow, zpow_neg]
  field_simp [hz, zpow_ne_zero n hz]

private lemma iteratedDeriv_cexp_neg (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ Complex.exp (-z)) =
      fun z : ℂ ↦ (-1 : ℂ) ^ k * Complex.exp (-z) := by
  induction k with
  | zero => ext z; simp
  | succ k ih =>
    ext z
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ k * Complex.exp (-w))
        ((-1 : ℂ) ^ k * (Complex.exp (-z) * (-1))) z :=
      ((hasDerivAt_id z).neg.cexp).const_mul ((-1 : ℂ) ^ k)
    rw [hd.deriv, pow_succ]; ring

/-- Residue evaluation of `∮_{|z|=s} exp(-z) / z^(2 + n) dz` for `n ≥ -1` and `s > 0`. -/
theorem kruskalIntegrand_circleIntegral_ge_neg_one {s : ℝ} (hs : 0 < s) {n : ℤ} (hn : -1 ≤ n) :
    (∮ z in C(0, s), Complex.exp (-z) / z ^ (2 + n)) =
      2 * π * I * (-1 : ℂ) ^ (1 + n).toNat / ((1 + n).toNat.factorial : ℂ) := by
  set k : ℕ := (1 + n).toNat
  have hk : (2 + n : ℤ) = (k + 1 : ℕ) := by omega
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-z)) (closedBall 0 s) :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hs k
  have hcongr : (∮ z in C(0, s), Complex.exp (-z) / z ^ (2 + n)) =
      ∮ z in C(0, s), (1 / (z - 0) ^ (k + 1)) • Complex.exp (-z) :=
    circleIntegral.integral_congr hs.le fun z _ ↦ by
      rw [hk, zpow_natCast, sub_zero, smul_eq_mul, one_div_mul_eq_div]
  have h0 : iteratedDeriv k (fun z : ℂ ↦ Complex.exp (-z)) 0 = (-1 : ℂ) ^ k := by
    rw [iteratedDeriv_cexp_neg]; simp
  rw [hcongr, hcauchy, h0, smul_eq_mul, div_mul_eq_mul_div]

/-- Exact Exotic Kruskal inverse Z-transformation contour integral for `n ≥ -1` and `s > 0`. -/
theorem exoticKruskal_contour_ge_neg_one {s : ℝ} (hs : 0 < s) (G M : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    ((16 * G ^ 2 * M ^ 2 : ℂ) / (2 * π * I)) *
        (∮ z in C(0, s), Complex.exp (-z) / z ^ (2 + n)) =
      (16 * G ^ 2 * M ^ 2 : ℂ) * ((-1 : ℂ) ^ (1 + n).toNat) /
        ((1 + n).toNat.factorial : ℂ) := by
  have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [kruskalIntegrand_circleIntegral_ge_neg_one hs hn]
  field_simp [h2piI]

/-- Vanishing of the Exotic Kruskal contour integral for `n < -1` and `s > 0`. -/
theorem exoticKruskal_contour_lt_neg_one {s : ℝ} (hs : 0 < s) {n : ℤ} (hn : n < -1) :
    (∮ z in C(0, s), Complex.exp (-z) / z ^ (2 + n)) = 0 := by
  set m : ℕ := (-2 - n).toNat
  have hm : (2 + n : ℤ) = -(m : ℤ) := by omega
  have hent : Differentiable ℂ (fun z : ℂ ↦ z ^ m * Complex.exp (-z)) :=
    (differentiable_pow m).mul (Complex.differentiable_exp.comp differentiable_neg)
  have hcongr : (∮ z in C(0, s), Complex.exp (-z) / z ^ (2 + n)) =
      ∮ z in C(0, s), z ^ m * Complex.exp (-z) :=
    circleIntegral.integral_congr hs.le fun z _ ↦ by
      rw [hm, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
  rw [hcongr]
  exact hent.diffContOnCl.circleIntegral_eq_zero hs.le

/-- Laurent series expansion `exp(-z) / z^(2 + n) = ∑' m : ℕ, ((-1)^m / m!) z^(m - n - 2)` on
`ℂ \ {0}`. -/
theorem kruskalIntegrand_laurent_tsum (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    kruskalIntegrand n z =
      ∑' m : ℕ, ((-1 : ℂ) ^ m / (m.factorial : ℂ)) * z ^ ((m : ℤ) - n - 2) := by
  rw [kruskalIntegrand_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, div_eq_mul_inv,
    ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  have hpow : (-z) ^ m = (-1 : ℂ) ^ m * z ^ (m : ℤ) := by
    rw [neg_eq_neg_one_mul, mul_pow, zpow_natCast]
  have hzpow : z ^ (m : ℤ) * (z ^ (2 + n))⁻¹ = z ^ ((m : ℤ) - n - 2) := by
    rw [← zpow_neg, ← zpow_add₀ hz]; congr 1; ring
  rw [hpow, ← hzpow]; ring

/-- Bilateral Laurent coefficient sequence of the Exotic Kruskal `(T, R)` conformal factor:
`((-1)^(1 + n) / (1 + n)!) (16 G² M²)` for `n ≥ -1` and `0` for `n < -1`. -/
def exoticKruskalLaurentSeq (G M : ℝ) (n : ℤ) : ℂ :=
  if -1 ≤ n then
    ((-1 : ℂ) ^ (1 + n).toNat / ((1 + n).toNat.factorial : ℂ)) * (16 * G ^ 2 * M ^ 2 : ℂ)
  else 0

/-- The bilateral `zTransform` of `exoticKruskalLaurentSeq G M` equals
`(16 G² M²) (exp(-z) / z)` on `ℂ \ {0}`. -/
theorem zTransform_exoticKruskalLaurentSeq (G M : ℝ) {z : ℂ} (hz : z ≠ 0) :
    zTransform (exoticKruskalLaurentSeq G M) z =
      (16 * G ^ 2 * M ^ 2 : ℂ) * (Complex.exp (-z) / z) := by
  rw [zTransform_def]
  let f : ℕ → ℤ := fun m ↦ (m : ℤ) - 1
  have hf : Function.Injective f := fun a b h ↦ by dsimp only [f] at h; omega
  have hsupp : Function.support (fun n : ℤ ↦ z ^ n • exoticKruskalLaurentSeq G M n) ⊆
      Set.range f := by
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hnr
    have hlt : ¬(-1 ≤ n) := fun hge ↦ hnr ⟨(1 + n).toNat, by dsimp only [f]; omega⟩
    exact hn (by simp [exoticKruskalLaurentSeq, hlt])
  rw [← hf.tsum_eq hsupp]
  have hterm : (fun m : ℕ ↦ z ^ f m • exoticKruskalLaurentSeq G M (f m)) =
      fun m : ℕ ↦ ((-z) ^ m / (m.factorial : ℂ)) * ((16 * G ^ 2 * M ^ 2 : ℂ) / z) := by
    ext m
    have hge : (-1 : ℤ) ≤ (m : ℤ) - 1 := by omega
    have htoNat : (1 + ((m : ℤ) - 1)).toNat = m := by omega
    have hzpow : z ^ ((m : ℤ) - 1) = z ^ m * z⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hz, zpow_natCast, zpow_neg_one]
    have hneg : (-z) ^ m = (-1 : ℂ) ^ m * z ^ m := by rw [neg_eq_neg_one_mul, mul_pow]
    dsimp only [f, exoticKruskalLaurentSeq]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hge), htoNat, hzpow, hneg, smul_eq_mul]
    ring
  rw [hterm, tsum_mul_right, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  ring

end ContourIntegrals

/-! ### 2. Smooth Implicit Kruskal Radius and Exterior Schwarzschild--Kruskal Coordinates -/

section ImplicitRadiusAndExterior

private lemma contDiff_coord4 (i : Fin 4) : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x i) :=
  contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i

/-- Dimensionless Kruskal radial profile `Φ(u) = (1 - u) exp(u)` relating `u = r / (2 G M)` to
`T² - R²`. -/
def kruskalPhi (u : ℝ) : ℝ :=
  (1 - u) * Real.exp u

private lemma hasDerivAt_kruskalPhi (u : ℝ) :
    HasDerivAt kruskalPhi (-u * Real.exp u) u := by
  unfold kruskalPhi
  convert ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul (Real.hasDerivAt_exp u) using 1
  simp only [Pi.sub_apply]
  ring

private lemma contDiff_kruskalPhi : ContDiff ℝ ∞ kruskalPhi :=
  (contDiff_const.sub contDiff_id).mul Real.contDiff_exp

/-- `kruskalPhi` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_kruskalPhi : StrictAntiOn kruskalPhi (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) contDiff_kruskalPhi.continuous.continuousOn ?_
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_kruskalPhi u).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu) (Real.exp_pos u)

private lemma exists_nonneg_kruskalPhi_eq {y : ℝ} (hy : y ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ kruskalPhi u = y := by
  have hb_nonneg : 0 ≤ 2 - y := by linarith
  have hb_le : kruskalPhi (2 - y) ≤ y := by
    unfold kruskalPhi
    have hmul : (y - 1) * Real.exp (2 - y) ≤ (y - 1) * 1 :=
      mul_le_mul_of_nonpos_left (Real.one_le_exp hb_nonneg) (by linarith)
    linarith
  have h0 : kruskalPhi 0 = 1 := by simp [kruskalPhi]
  rcases intermediate_value_Icc' hb_nonneg contDiff_kruskalPhi.continuous.continuousOn
      ⟨hb_le, h0 ▸ hy⟩ with ⟨u, hu, rfl⟩
  exact ⟨u, hu.1, rfl⟩

/-- Smooth inverse `kruskalUnitRadius : ℝ → ℝ` solving `(1 - u) exp(u) = y` with `u ≥ 0` for
`y ≤ 1` (and `0` for `y > 1`). -/
def kruskalUnitRadius (y : ℝ) : ℝ :=
  if hy : y ≤ 1 then Classical.choose (exists_nonneg_kruskalPhi_eq hy) else 0

/-- Nonnegativity of `kruskalUnitRadius y` for all `y : ℝ`. -/
theorem kruskalUnitRadius_nonneg (y : ℝ) : 0 ≤ kruskalUnitRadius y := by
  unfold kruskalUnitRadius
  split_ifs with hy
  · exact (Classical.choose_spec (exists_nonneg_kruskalPhi_eq hy)).1
  · exact le_rfl

/-- Right-inverse identity `kruskalPhi (kruskalUnitRadius y) = y` for `y ≤ 1`. -/
theorem kruskalPhi_kruskalUnitRadius {y : ℝ} (hy : y ≤ 1) :
    kruskalPhi (kruskalUnitRadius y) = y := by
  unfold kruskalUnitRadius
  simp only [hy, ↓reduceDIte]
  exact (Classical.choose_spec (exists_nonneg_kruskalPhi_eq hy)).2

/-- Left-inverse identity `kruskalUnitRadius (kruskalPhi u) = u` for `0 ≤ u`. -/
theorem kruskalUnitRadius_kruskalPhi {u : ℝ} (hu : 0 ≤ u) :
    kruskalUnitRadius (kruskalPhi u) = u := by
  have hy : kruskalPhi u ≤ 1 := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp [kruskalPhi]
    · exact (strictAntiOn_kruskalPhi (Set.self_mem_Ici) hu hpos).le.trans (by simp [kruskalPhi])
  exact strictAntiOn_kruskalPhi.injOn (kruskalUnitRadius_nonneg _) hu
    (kruskalPhi_kruskalUnitRadius hy)

/-- Strict positivity `0 < kruskalUnitRadius y` for `y < 1`. -/
theorem kruskalUnitRadius_pos {y : ℝ} (hy : y < 1) : 0 < kruskalUnitRadius y := by
  rcases eq_or_lt_of_le (kruskalUnitRadius_nonneg y) with hzero | hpos
  · exfalso
    have hphi := kruskalPhi_kruskalUnitRadius hy.le
    rw [← hzero] at hphi
    simp [kruskalPhi] at hphi
    linarith
  · exact hpos

@[simp]
theorem kruskalUnitRadius_one : kruskalUnitRadius 1 = 0 := by
  simpa [kruskalPhi] using kruskalUnitRadius_kruskalPhi (le_rfl : (0 : ℝ) ≤ 0)

@[simp]
theorem kruskalUnitRadius_zero : kruskalUnitRadius 0 = 1 := by
  simpa [kruskalPhi] using kruskalUnitRadius_kruskalPhi (by norm_num : (0 : ℝ) ≤ 1)

/-- `C^∞` smoothness of `kruskalUnitRadius` on `(-∞, 1)` via the inverse function theorem. -/
theorem contDiffOn_kruskalUnitRadius : ContDiffOn ℝ ∞ kruskalUnitRadius (Set.Iio 1) := by
  intro y₀ hy₀
  rw [Set.mem_Iio] at hy₀
  set u₀ : ℝ := kruskalUnitRadius y₀
  have hu₀ : 0 < u₀ := kruskalUnitRadius_pos hy₀
  have hy₀_eq : kruskalPhi u₀ = y₀ := kruskalPhi_kruskalUnitRadius hy₀.le
  set c : ℝ := -u₀ * Real.exp u₀
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hu₀.ne') (Real.exp_ne_zero u₀)
  let f' : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ c * x
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun r x ↦ by simp [mul_left_comm]
      invFun := fun x ↦ c⁻¹ * x
      left_inv := fun x ↦ inv_mul_cancel_left₀ hc x
      right_inv := fun x ↦ mul_inv_cancel_left₀ hc x
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hf : ContDiffAt ℝ ∞ kruskalPhi u₀ := contDiff_kruskalPhi.contDiffAt
  have hf' : HasFDerivAt kruskalPhi (f' : ℝ →L[ℝ] ℝ) u₀ := by
    rw [hasFDerivAt_iff_hasDerivAt]
    simpa [f', c] using hasDerivAt_kruskalPhi u₀
  have htop : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hleft : ∀ᶠ u in 𝓝 u₀, kruskalUnitRadius (kruskalPhi u) = u :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu₀) fun u hu ↦
      kruskalUnitRadius_kruskalPhi (Set.mem_Ioi.mp hu).le
  have heq : kruskalUnitRadius =ᶠ[𝓝 (kruskalPhi u₀)] hf.localInverse hf' htop :=
    (hf.hasStrictFDerivAt hf' htop).localInverse_unique hleft
  exact (hy₀_eq ▸ (hf.to_localInverse hf' htop).congr_of_eventuallyEq heq).contDiffWithinAt

/-- Implicit Kruskal radial coordinate `r(G, M, T, R) = 2 G M kruskalUnitRadius (T² - R²)` solving
`T² - R² = (1 - r / (2 G M)) exp(r / (2 G M))`. -/
def kruskalImplicitRadius (G M T R : ℝ) : ℝ :=
  2 * G * M * kruskalUnitRadius (T ^ 2 - R ^ 2)

/-- Strict positivity of `kruskalImplicitRadius G M T R` on `{T² - R² < 1}` for `G, M > 0`. -/
theorem kruskalImplicitRadius_pos {G M T R : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hTR : T ^ 2 - R ^ 2 < 1) :
    0 < kruskalImplicitRadius G M T R :=
  mul_pos (mul_pos (mul_pos two_pos hG) hM) (kruskalUnitRadius_pos hTR)

/-- Exact implicit Kruskal equation `(1 - r / (2 G M)) exp(r / (2 G M)) = T² - R²` for
`T² - R² ≤ 1` and `G, M > 0`. -/
theorem kruskalImplicitRadius_implicit_eq {G M T R : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hTR : T ^ 2 - R ^ 2 ≤ 1) :
    (1 - kruskalImplicitRadius G M T R / (2 * G * M)) *
        Real.exp (kruskalImplicitRadius G M T R / (2 * G * M)) = T ^ 2 - R ^ 2 := by
  have h2GM : 2 * G * M ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hG.ne') hM.ne'
  unfold kruskalImplicitRadius
  rw [mul_div_cancel_left₀ _ h2GM]
  exact kruskalPhi_kruskalUnitRadius hTR

/-- Horizon characterization: on `{T² - R² < 1}` (`G, M > 0`), `r(T, R) = 2 G M` holds if and only
if `T = R` or `T = -R`. -/
theorem kruskalImplicitRadius_eq_horizon_iff {G M T R : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hTR : T ^ 2 - R ^ 2 < 1) :
    kruskalImplicitRadius G M T R = 2 * G * M ↔ T = R ∨ T = -R := by
  have h2GM : 2 * G * M ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hG.ne') hM.ne'
  constructor
  · intro hr
    have hphi := kruskalImplicitRadius_implicit_eq hG hM hTR.le
    rw [hr, div_self h2GM, sub_self, zero_mul] at hphi
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hphi.symm)
  · rintro (rfl | rfl) <;> simp [kruskalImplicitRadius]

/-- Smoothness of `x ↦ kruskalImplicitRadius G M (x 0) (x 1)` on `{x | x 0² - x 1² < 1}`. -/
theorem contDiffOn_kruskalImplicitRadius (G M : ℝ) {s : Set (Fin 4 → ℝ)}
    (hs : ∀ x ∈ s, x 0 ^ 2 - x 1 ^ 2 < 1) :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ kruskalImplicitRadius G M (x 0) (x 1)) s :=
  contDiffOn_const.mul <| contDiffOn_kruskalUnitRadius.comp
    (((contDiff_coord4 0).pow 2).sub ((contDiff_coord4 1).pow 2)).contDiffOn hs

/-- Exterior Kruskal timelike coordinate
`T(t, r) = √(r / (2 G m) - 1) exp(r / (4 G m)) sinh(t / (4 G m))`. -/
def kruskalT (G m t r : ℝ) : ℝ :=
  Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) * Real.sinh (t / (4 * G * m))

/-- Exterior Kruskal radial coordinate
`R(t, r) = √(r / (2 G m) - 1) exp(r / (4 G m)) cosh(t / (4 G m))`. -/
def kruskalR (G m t r : ℝ) : ℝ :=
  Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) * Real.cosh (t / (4 * G * m))

/-- Exact implicit Kruskal relation `T(t, r)² - R(t, r)² = (1 - r / (2 G m)) exp(r / (2 G m))`
for `G, m > 0` and `2 G m ≤ r`. -/
theorem kruskalT_sq_sub_kruskalR_sq {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m ≤ r) :
    kruskalT G m t r ^ 2 - kruskalR G m t r ^ 2 =
      (1 - r / (2 * G * m)) * Real.exp (r / (2 * G * m)) := by
  have h2Gm : 0 < 2 * G * m := mul_pos (mul_pos two_pos hG) hm
  have hrad : 0 ≤ r / (2 * G * m) - 1 := sub_nonneg.mpr ((one_le_div h2Gm).mpr hr)
  have hexp : Real.exp (r / (4 * G * m)) ^ 2 = Real.exp (r / (2 * G * m)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hhyp : Real.sinh (t / (4 * G * m)) ^ 2 - Real.cosh (t / (4 * G * m)) ^ 2 = -1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (t / (4 * G * m))]
  unfold kruskalT kruskalR
  calc (Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) *
          Real.sinh (t / (4 * G * m))) ^ 2 -
        (Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) *
          Real.cosh (t / (4 * G * m))) ^ 2
      = Real.sqrt (r / (2 * G * m) - 1) ^ 2 * Real.exp (r / (4 * G * m)) ^ 2 *
          (Real.sinh (t / (4 * G * m)) ^ 2 - Real.cosh (t / (4 * G * m)) ^ 2) := by ring
    _ = (1 - r / (2 * G * m)) * Real.exp (r / (2 * G * m)) := by
          rw [Real.sq_sqrt hrad, hexp, hhyp]; ring

/-- Compatibility of `kruskalImplicitRadius` with exterior `(t, r)` coordinates. -/
theorem kruskalImplicitRadius_kruskalTR {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m ≤ r) :
    kruskalImplicitRadius G m (kruskalT G m t r) (kruskalR G m t r) = r := by
  have h2Gm_pos : 0 < 2 * G * m := mul_pos (mul_pos two_pos hG) hm
  unfold kruskalImplicitRadius
  rw [kruskalT_sq_sub_kruskalR_sq hG hm t hr]
  change 2 * G * m * kruskalUnitRadius (kruskalPhi (r / (2 * G * m))) = r
  rw [kruskalUnitRadius_kruskalPhi (div_nonneg (h2Gm_pos.le.trans hr) h2Gm_pos.le),
    mul_div_cancel₀ _ h2Gm_pos.ne']

/-- Ratio `T(t, r) / R(t, r) = tanh(t / (4 G m))` in the exterior region `r > 2 G m`. -/
theorem kruskalT_div_kruskalR_eq_tanh {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    kruskalT G m t r / kruskalR G m t r = Real.tanh (t / (4 * G * m)) := by
  have h2Gm : 0 < 2 * G * m := mul_pos (mul_pos two_pos hG) hm
  have hrad_pos : 0 < r / (2 * G * m) - 1 := sub_pos.mpr ((one_lt_div h2Gm).mpr hr)
  have hA_ne : Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hrad_pos).ne' (Real.exp_ne_zero _)
  unfold kruskalT kruskalR
  rw [mul_div_mul_left _ _ hA_ne, Real.tanh_eq_sinh_div_cosh]

/-- Asymptotic future horizon limit `T(t, r) / R(t, r) → 1` as `t → +∞` (`r > 2 G m`). -/
theorem tendsto_kruskal_ratio_atTop {G m : ℝ} (hG : 0 < G) (hm : 0 < m)
    {r : ℝ} (hr : 2 * G * m < r) :
    Tendsto (fun t : ℝ ↦ kruskalT G m t r / kruskalR G m t r) atTop (𝓝 1) := by
  simp_rw [kruskalT_div_kruskalR_eq_tanh hG hm _ hr]
  exact Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const (by positivity))

/-- Asymptotic past horizon limit `T(t, r) / R(t, r) → -1` as `t → -∞` (`r > 2 G m`). -/
theorem tendsto_kruskal_ratio_atBot {G m : ℝ} (hG : 0 < G) (hm : 0 < m)
    {r : ℝ} (hr : 2 * G * m < r) :
    Tendsto (fun t : ℝ ↦ kruskalT G m t r / kruskalR G m t r) atBot (𝓝 (-1)) := by
  simp_rw [kruskalT_div_kruskalR_eq_tanh hG hm _ hr]
  exact Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const (by positivity))

/-- Exterior Schwarzschild coordinate domain `{x : Fin 4 → ℝ | 2 G m < x 1 ∧ x 2 ∈ (0, π)}`. -/
def kruskalExteriorDomain (G m : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | 2 * G * m < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' := (isOpen_Ioi.preimage (continuous_apply 1)).inter
    (isOpen_Ioo.preimage (continuous_apply 2))

/-- Nonemptiness of `kruskalExteriorDomain G m`. -/
theorem kruskalExteriorDomain_nonempty (G m : ℝ) :
    (kruskalExteriorDomain G m : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![0, 2 * G * m + 1, Real.pi / 2, 0], by simp,
    ⟨div_pos Real.pi_pos two_pos, div_lt_self Real.pi_pos one_lt_two⟩⟩

/-- Diagonal metric components of the exterior Schwarzschild spacetime in `(t, r, θ, φ)`
coordinates. -/
def schwarzschildExteriorDiag (G m : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 - 2 * G * m / x 1), (1 - 2 * G * m / x 1)⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

private lemma contDiffOn_schwarzschildExteriorDiag {G m : ℝ} (hG : 0 < G) (hm : 0 < m) :
    ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ schwarzschildExteriorDiag G m x i)
      (kruskalExteriorDomain G m) := by
  have hr_ne : ∀ x ∈ kruskalExteriorDomain G m, x 1 ≠ 0 := fun x hx ↦
    ((mul_pos (mul_pos two_pos hG) hm).trans hx.1).ne'
  have hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ 1 - 2 * G * m / x 1)
      (kruskalExteriorDomain G m) :=
    contDiffOn_const.sub (contDiffOn_const.div (contDiff_coord4 1).contDiffOn hr_ne)
  have hf_ne : ∀ x ∈ kruskalExteriorDomain G m, 1 - 2 * G * m / x 1 ≠ 0 := fun x hx ↦
    (sub_pos.mpr ((div_lt_one ((mul_pos (mul_pos two_pos hG) hm).trans hx.1)).mpr hx.1)).ne'
  intro i; fin_cases i
  · exact hf.neg
  · exact hf.inv hf_ne
  · exact ((contDiff_coord4 1).pow 2).contDiffOn
  · exact (((contDiff_coord4 1).pow 2).mul
      ((Real.contDiff_sin.comp (contDiff_coord4 2)).pow 2)).contDiffOn

private lemma schwarzschildExteriorDiag_ne_zero {G m : ℝ} (hG : 0 < G) (hm : 0 < m) :
    ∀ x ∈ kruskalExteriorDomain G m, ∀ i : Fin 4, schwarzschildExteriorDiag G m x i ≠ 0 := by
  intro x hx i
  have hr_pos : 0 < x 1 := (mul_pos (mul_pos two_pos hG) hm).trans hx.1
  have hf_pos : 0 < 1 - 2 * G * m / x 1 := sub_pos.mpr ((div_lt_one hr_pos).mpr hx.1)
  have hsin_pos : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  fin_cases i
  · exact (neg_lt_zero.mpr hf_pos).ne
  · exact (inv_pos.mpr hf_pos).ne'
  · exact (sq_pos_of_pos hr_pos).ne'
  · exact (mul_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hsin_pos)).ne'

/-- Smooth exterior Schwarzschild metric on `kruskalExteriorDomain G m`. -/
def schwarzschildExteriorMetric (G m : ℝ) (hG : 0 < G) (hm : 0 < m) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := kruskalExteriorDomain G m) :=
  coordDiagMetric (kruskalExteriorDomain G m) (schwarzschildExteriorDiag G m)
    (contDiffOn_schwarzschildExteriorDiag hG hm) (schwarzschildExteriorDiag_ne_zero hG hm)

/-- The exterior Schwarzschild metric has Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_schwarzschildExteriorMetric (G m : ℝ) (hG : 0 < G) (hm : 0 < m) :
    TauCeti.Manifold.IsLorentzianMetric 3 (schwarzschildExteriorMetric G m hG hm) := by
  refine isLorentzianMetric_coordDiagMetric (kruskalExteriorDomain G m)
    (schwarzschildExteriorDiag G m) (contDiffOn_schwarzschildExteriorDiag hG hm)
    (fun x hx ↦ neg_lt_zero.mpr (sub_pos.mpr
      ((div_lt_one ((mul_pos (mul_pos two_pos hG) hm).trans hx.1)).mpr hx.1)))
    (fun x hx ↦ inv_pos.mpr (sub_pos.mpr
      ((div_lt_one ((mul_pos (mul_pos two_pos hG) hm).trans hx.1)).mpr hx.1)))
    (fun x hx ↦ sq_pos_of_pos ((mul_pos (mul_pos two_pos hG) hm).trans hx.1))
    (fun x hx ↦ mul_pos (sq_pos_of_pos ((mul_pos (mul_pos two_pos hG) hm).trans hx.1))
      (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2)))

end ImplicitRadiusAndExterior

/-! ### 3. Exotic Kruskal `(T, R, θ, φ)` Metric, Signature Alternation, and `4 → 2` Reduction -/

section ExoticKruskalTR

/-- Lorentzian `(3, 1)` certification for diagonal 4-metrics whose timelike coordinate is index `1`
(`d x 1 < 0` and `0 < d x 0, d x 2, d x 3`). -/
theorem isLorentzianMetric_coordDiagMetric_timelike1 (U : Opens (Fin 4 → ℝ))
    (d : (Fin 4 → ℝ) → Fin 4 → ℝ) (hd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (h0 : ∀ x ∈ U, 0 < d x 0) (h1 : ∀ x ∈ U, d x 1 < 0)
    (h2 : ∀ x ∈ U, 0 < d x 2) (h3 : ∀ x ∈ U, 0 < d x 3) :
    let hne : ∀ x ∈ U, ∀ i : Fin 4, d x i ≠ 0 := fun x hx i ↦ by
      fin_cases i
      · exact (h0 x hx).ne'
      · exact (h1 x hx).ne
      · exact (h2 x hx).ne'
      · exact (h3 x hx).ne'
    TauCeti.Manifold.IsLorentzianMetric 3 (coordDiagMetric U d hd hne) := by
  intro hne
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  let g := coordDiagMetric U d hd hne
  let Q : QuadraticForm ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) := (g x).toBilinForm.toQuadraticMap
  let e : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := coordFrameVec U x
  have he_eval (i j : Fin 4) : g x (e i) (e j) = if i = j then d x.1 i else 0 := by
    rw [show g = coordDiagMetric U d hd hne from rfl, coordDiagMetric_apply]
    dsimp only [e]
    rw [tangentSpaceOpenEquiv_coordFrameVec, tangentSpaceOpenEquiv_coordFrameVec]
    fin_cases i <;> fin_cases j <;> simp
  let idx : Fin 3 → Fin 4 := ![0, 2, 3]
  have hQ_pos : 3 ≤ _root_.sigPos Q := by
    let v : Fin 3 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun i ↦ e (idx i)
    have hv_orth : Q.polarBilin.IsOrthoᵢ v := by
      intro i j hij
      have hidx_ne : idx i ≠ idx j := by fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
      have heij := he_eval (idx i) (idx j)
      have heji := he_eval (idx j) (idx i)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hidx_ne h)] at heij
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hidx_ne h.symm)] at heji
      change Q.polarBilin (e (idx i)) (e (idx j)) = 0
      dsimp only [Q]; rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
      change (g x) (e (idx i)) (e (idx j)) + (g x) (e (idx j)) (e (idx i)) = 0
      rw [heij, heji, add_zero]
    have hv_pos : ∀ i : Fin 3, 0 < Q (v i) := fun i ↦ by
      change 0 < g x (e (idx i)) (e (idx i))
      rw [he_eval]; simp only [↓reduceIte]
      fin_cases i
      · exact h0 x.1 x.2
      · exact h2 x.1 x.2
      · exact h3 x.1 x.2
    simpa only [Fintype.card_fin] using QuadraticForm.card_le_sigPos_of_isOrthoᵢ hv_orth hv_pos
  have hQ_neg : 1 ≤ _root_.sigNeg Q := by
    let w : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun _ ↦ e 1
    have hw_orth : Q.polarBilin.IsOrthoᵢ w := fun i j hij ↦ by
      fin_cases i; fin_cases j; exact False.elim (hij rfl)
    have hw_neg : ∀ i : Fin 1, Q (w i) < 0 := fun _ ↦ by
      change g x (e 1) (e 1) < 0; rw [he_eval]; simpa only [↓reduceIte] using h1 x.1 x.2
    simpa only [Fintype.card_fin] using QuadraticForm.card_le_sigNeg_of_isOrthoᵢ hw_orth hw_neg
  have hndQ : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hndQ
  have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = 4 := by
    change Module.finrank ℝ (Fin 4 → ℝ) = 4; simp
  rw [hrank] at hsum
  rw [Prod.ext_iff, TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst g x,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd g x]
  dsimp only [Q] at hQ_pos hQ_neg hsum
  exact ⟨by omega, by omega⟩

/-- Conformal prefactor `((-1)^(1 + n) / (1 + n)!) (16 G² M²)` on the `n`-th Exotic Kruskal
slice for `n ≥ -1`, and `0` for `n < -1`. -/
def exoticKruskalCoeff (G M : ℝ) (n : ℤ) : ℝ :=
  if -1 ≤ n then
    ((-1 : ℝ) ^ (1 + n).toNat / ((1 + n).toNat.factorial : ℝ)) * (16 * G ^ 2 * M ^ 2)
  else 0

/-- Unfolding lemma for `exoticKruskalCoeff`. -/
theorem exoticKruskalCoeff_def (G M : ℝ) (n : ℤ) :
    exoticKruskalCoeff G M n =
      if -1 ≤ n then
        ((-1 : ℝ) ^ (1 + n).toNat / ((1 + n).toNat.factorial : ℝ)) * (16 * G ^ 2 * M ^ 2)
      else 0 := by
  rfl

/-- Evaluation of `exoticKruskalCoeff G M n` for `n ≥ -1`. -/
theorem exoticKruskalCoeff_of_ge_neg_one {G M : ℝ} {n : ℤ} (hn : -1 ≤ n) :
    exoticKruskalCoeff G M n =
      ((-1 : ℝ) ^ (1 + n).toNat / ((1 + n).toNat.factorial : ℝ)) * (16 * G ^ 2 * M ^ 2) := by
  unfold exoticKruskalCoeff
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hn)

/-- Vanishing of `exoticKruskalCoeff G M n` for `n < -1`. -/
theorem exoticKruskalCoeff_of_lt_neg_one (G M : ℝ) {n : ℤ} (hn : n < -1) :
    exoticKruskalCoeff G M n = 0 := by
  unfold exoticKruskalCoeff
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)

/-- Real-to-complex compatibility of `exoticKruskalCoeff` with `exoticKruskalLaurentSeq`. -/
theorem ofReal_exoticKruskalCoeff (G M : ℝ) (n : ℤ) :
    (exoticKruskalCoeff G M n : ℂ) = exoticKruskalLaurentSeq G M n := by
  unfold exoticKruskalCoeff exoticKruskalLaurentSeq
  split_ifs with hn
  · push_cast
    rfl
  · simp

/-- Nonvanishing of `exoticKruskalCoeff G M n` for `G, M ≠ 0` and `n ≥ -1`. -/
theorem exoticKruskalCoeff_ne_zero {G M : ℝ} (hG : G ≠ 0) (hM : M ≠ 0) {n : ℤ} (hn : -1 ≤ n) :
    exoticKruskalCoeff G M n ≠ 0 := by
  rw [exoticKruskalCoeff_of_ge_neg_one hn]
  exact mul_ne_zero
    (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hG)) (pow_ne_zero 2 hM))

/-- Open `n`-th Kruskal strip `{x : Fin 4 → ℝ | x 0 ∈ (n, n + 1) ∧ x 0² - x 1² < 1 ∧ x 2 ∈ (0, π)}`
in `(T, R, θ, φ)` coordinates. -/
def exoticKruskalStrip (n : ℤ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ |
    x 0 ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∧ x 0 ^ 2 - x 1 ^ 2 < 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Iio.preimage (((continuous_apply 0).pow 2).sub ((continuous_apply 1).pow 2))).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))

@[simp]
theorem mem_exoticKruskalStrip_iff (n : ℤ) (x : Fin 4 → ℝ) :
    x ∈ exoticKruskalStrip n ↔
      x 0 ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∧ x 0 ^ 2 - x 1 ^ 2 < 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := by
  rfl

/-- Every Kruskal strip `exoticKruskalStrip n` is nonempty. -/
theorem exoticKruskalStrip_nonempty (n : ℤ) :
    (exoticKruskalStrip n : Set (Fin 4 → ℝ)).Nonempty := by
  refine ⟨![(n : ℝ) + 1 / 2, |(n : ℝ) + 1 / 2| + 1, Real.pi / 2, 0], ?_⟩
  refine ⟨by simp; norm_num, ?_,
    ⟨div_pos Real.pi_pos two_pos, div_lt_self Real.pi_pos one_lt_two⟩⟩
  have hsq : ((n : ℝ) + 1 / 2) ^ 2 = |(n : ℝ) + 1 / 2| ^ 2 := (sq_abs _).symm
  have habs : 0 ≤ |(n : ℝ) + 1 / 2| := abs_nonneg _
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- On `exoticKruskalStrip n`, the integer slice index satisfies `⌊T⌋ = n`. -/
theorem floor_eq_of_mem_exoticKruskalStrip {n : ℤ} {x : Fin 4 → ℝ}
    (hx : x ∈ exoticKruskalStrip n) :
    ⌊x 0⌋ = n :=
  Int.floor_eq_iff.mpr ⟨hx.1.1.le, hx.1.2⟩

/-- Diagonal components of the Exotic Kruskal `(T, R, θ, φ)` metric on slice `n`. -/
def exoticKruskalTRDiag (G M : ℝ) (n : ℤ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-exoticKruskalCoeff G M n, exoticKruskalCoeff G M n,
    kruskalImplicitRadius G M (x 0) (x 1) ^ 2,
    kruskalImplicitRadius G M (x 0) (x 1) ^ 2 * Real.sin (x 2) ^ 2]

@[simp]
theorem exoticKruskalTRDiag_zero (G M : ℝ) (n : ℤ) (x : Fin 4 → ℝ) :
    exoticKruskalTRDiag G M n x 0 = -exoticKruskalCoeff G M n := by
  rfl

@[simp]
theorem exoticKruskalTRDiag_one (G M : ℝ) (n : ℤ) (x : Fin 4 → ℝ) :
    exoticKruskalTRDiag G M n x 1 = exoticKruskalCoeff G M n := by
  rfl

/-- Vanishing of the `T` metric component `exoticKruskalTRDiag G M n x 0` for `n < -1`. -/
theorem exoticKruskalTRDiag_zero_of_lt_neg_one (G M : ℝ) {n : ℤ} (hn : n < -1)
    (x : Fin 4 → ℝ) :
    exoticKruskalTRDiag G M n x 0 = 0 := by
  rw [exoticKruskalTRDiag_zero, exoticKruskalCoeff_of_lt_neg_one G M hn, neg_zero]

/-- Vanishing of the `R` metric component `exoticKruskalTRDiag G M n x 1` for `n < -1`. -/
theorem exoticKruskalTRDiag_one_of_lt_neg_one (G M : ℝ) {n : ℤ} (hn : n < -1)
    (x : Fin 4 → ℝ) :
    exoticKruskalTRDiag G M n x 1 = 0 := by
  rw [exoticKruskalTRDiag_one, exoticKruskalCoeff_of_lt_neg_one G M hn]

private lemma contDiffOn_exoticKruskalTRDiag (G M : ℝ) (n : ℤ) :
    ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ exoticKruskalTRDiag G M n x i) (exoticKruskalStrip n) := by
  have hr := contDiffOn_kruskalImplicitRadius G M (s := exoticKruskalStrip n) fun _ hx ↦ hx.2.1
  intro i; fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hr.pow 2
  · exact (hr.pow 2).mul (((Real.contDiff_sin.comp (contDiff_coord4 2)).pow 2).contDiffOn)

private lemma exoticKruskalTRDiag_ne_zero {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    {n : ℤ} (hn : -1 ≤ n) :
    ∀ x ∈ exoticKruskalStrip n, ∀ i : Fin 4, exoticKruskalTRDiag G M n x i ≠ 0 := by
  intro x hx i
  have hc := exoticKruskalCoeff_ne_zero hG.ne' hM.ne' hn
  have hr_pos := kruskalImplicitRadius_pos hG hM hx.2.1
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  fin_cases i
  · exact neg_ne_zero.mpr hc
  · exact hc
  · exact (sq_pos_of_pos hr_pos).ne'
  · exact (mul_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hsin_pos)).ne'

/-- Smooth Exotic Kruskal metric on `exoticKruskalStrip n` (`n ≥ -1`). -/
def exoticKruskalTRMetric (G M : ℝ) (hG : 0 < G) (hM : 0 < M) (n : ℤ) (hn : -1 ≤ n) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := exoticKruskalStrip n) :=
  coordDiagMetric (exoticKruskalStrip n) (exoticKruskalTRDiag G M n)
    (contDiffOn_exoticKruskalTRDiag G M n) (exoticKruskalTRDiag_ne_zero hG hM hn)

private lemma exoticKruskalCoeff_pos_of_odd {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    {n : ℤ} (hn : -1 ≤ n) (hodd : Odd n) :
    0 < exoticKruskalCoeff G M n := by
  rw [exoticKruskalCoeff_of_ge_neg_one hn]
  obtain ⟨k, rfl⟩ := hodd
  have heven : Even ((1 + (2 * k + 1)).toNat) := ⟨(k + 1).toNat, by omega⟩
  rw [heven.neg_one_pow]
  have hfact : 0 < ((1 + (2 * k + 1)).toNat.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_pos (div_pos one_pos hfact) (by positivity)

private lemma exoticKruskalCoeff_neg_of_even {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    {n : ℤ} (hn : -1 ≤ n) (heven : Even n) :
    exoticKruskalCoeff G M n < 0 := by
  rw [exoticKruskalCoeff_of_ge_neg_one hn]
  obtain ⟨k, rfl⟩ := heven
  have hodd : Odd ((1 + (k + k)).toNat) := ⟨k.toNat, by omega⟩
  rw [hodd.neg_one_pow]
  have hfact : 0 < ((1 + (k + k)).toNat.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos neg_one_lt_zero hfact) (by positivity)

/-- Explicit `(T, R)` causal role alternation across slices `n ≥ -1`: for odd `n`, `g_{TT} < 0`
(`T` timelike) and `g_{RR} > 0` (`R` spacelike); for even `n`, `g_{TT} > 0` (`T` spacelike) and
`g_{RR} < 0` (`R` timelike). -/
theorem exoticKruskal_signature_odd_even {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    {n : ℤ} (hn : -1 ≤ n) (x : Fin 4 → ℝ) :
    (Odd n → 0 < exoticKruskalCoeff G M n ∧
        exoticKruskalTRDiag G M n x 0 < 0 ∧ 0 < exoticKruskalTRDiag G M n x 1) ∧
      (Even n → exoticKruskalCoeff G M n < 0 ∧
        0 < exoticKruskalTRDiag G M n x 0 ∧ exoticKruskalTRDiag G M n x 1 < 0) :=
  ⟨fun hodd ↦
    let hc := exoticKruskalCoeff_pos_of_odd hG hM hn hodd
    ⟨hc, neg_lt_zero.mpr hc, hc⟩,
   fun heven ↦
    let hc := exoticKruskalCoeff_neg_of_even hG hM hn heven
    ⟨hc, neg_pos.mpr hc, hc⟩⟩

/-- For every slice `n ≥ -1`, `exoticKruskalTRMetric G M hG hM n hn` is a genuine Lorentzian
metric of signature `(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_exoticKruskalTRMetric {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    {n : ℤ} (hn : -1 ≤ n) :
    TauCeti.Manifold.IsLorentzianMetric 3 (exoticKruskalTRMetric G M hG hM n hn) := by
  rcases Int.even_or_odd n with heven | hodd
  · have hc := exoticKruskalCoeff_neg_of_even hG hM hn heven
    exact isLorentzianMetric_coordDiagMetric_timelike1 (exoticKruskalStrip n)
      (exoticKruskalTRDiag G M n) (contDiffOn_exoticKruskalTRDiag G M n)
      (fun _ _ ↦ neg_pos.mpr hc) (fun _ _ ↦ hc)
      (fun _ hx ↦ sq_pos_of_pos (kruskalImplicitRadius_pos hG hM hx.2.1))
      (fun _ hx ↦ mul_pos (sq_pos_of_pos (kruskalImplicitRadius_pos hG hM hx.2.1))
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2)))
  · have hc := exoticKruskalCoeff_pos_of_odd hG hM hn hodd
    exact isLorentzianMetric_coordDiagMetric (exoticKruskalStrip n)
      (exoticKruskalTRDiag G M n) (contDiffOn_exoticKruskalTRDiag G M n)
      (fun _ _ ↦ neg_lt_zero.mpr hc) (fun _ _ ↦ hc)
      (fun _ hx ↦ sq_pos_of_pos (kruskalImplicitRadius_pos hG hM hx.2.1))
      (fun _ hx ↦ mul_pos (sq_pos_of_pos (kruskalImplicitRadius_pos hG hM hx.2.1))
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2)))

/-- Open past Kruskal region `{x : Fin 4 → ℝ | x 0 < -1 ∧ x 0² - x 1² < 1 ∧ x 2 ∈ (0, π)}` where
the `4 → 2` dimensional reduction occurs. -/
def exoticKruskalPastDomain : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 0 < -1 ∧ x 0 ^ 2 - x 1 ^ 2 < 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Iio.preimage (continuous_apply 0)).inter
      ((isOpen_Iio.preimage (((continuous_apply 0).pow 2).sub ((continuous_apply 1).pow 2))).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))

/-- Nonemptiness of `exoticKruskalPastDomain`. -/
theorem exoticKruskalPastDomain_nonempty :
    (exoticKruskalPastDomain : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![-2, 3, Real.pi / 2, 0], by norm_num, by norm_num,
    ⟨div_pos Real.pi_pos two_pos, div_lt_self Real.pi_pos one_lt_two⟩⟩

/-- Every point `x ∈ exoticKruskalPastDomain` has slice index `⌊x 0⌋ < -1`. -/
theorem floor_lt_neg_one_of_mem_exoticKruskalPastDomain {x : Fin 4 → ℝ}
    (hx : x ∈ exoticKruskalPastDomain) :
    ⌊x 0⌋ < -1 :=
  Int.floor_lt.mpr (by simpa using hx.1)

/-- For `n < -1`, the entire Kruskal strip `exoticKruskalStrip n` lies inside
`exoticKruskalPastDomain` (`T < -1`). -/
theorem exoticKruskalStrip_subset_pastDomain {n : ℤ} (hn : n < -1) :
    (exoticKruskalStrip n : Set (Fin 4 → ℝ)) ⊆ exoticKruskalPastDomain := by
  intro x hx
  rcases hx with ⟨⟨_, hx0_lt⟩, hTR, hθ⟩
  have hn_le : n ≤ -2 := by omega
  have hn_real : (n : ℝ) ≤ -2 := by exact_mod_cast hn_le
  exact ⟨by linarith, hTR, hθ⟩

/-- Matrix field `diag(0, 0, r², r² sin² θ)` of the reduced `T < -1` metric `r² dΩ²`. -/
def exoticKruskalPastMatrix (G M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![0, 0, kruskalImplicitRadius G M (x 0) (x 1) ^ 2,
      kruskalImplicitRadius G M (x 0) (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- For `n < -1`, the diagonal metric matrix `Matrix.diagonal (exoticKruskalTRDiag G M n x)`
coincides with the rank-2 reduced past matrix `exoticKruskalPastMatrix G M x`. -/
theorem exoticKruskalTRDiag_eq_pastMatrix_of_lt_neg_one (G M : ℝ) {n : ℤ} (hn : n < -1)
    (x : Fin 4 → ℝ) :
    Matrix.diagonal (exoticKruskalTRDiag G M n x) = exoticKruskalPastMatrix G M x := by
  unfold exoticKruskalPastMatrix
  congr 1
  ext i
  fin_cases i
  · exact exoticKruskalTRDiag_zero_of_lt_neg_one G M hn x
  · exact exoticKruskalTRDiag_one_of_lt_neg_one G M hn x
  · rfl
  · rfl

private lemma contDiffOn_exoticKruskalPastMatrix (G M : ℝ) :
    ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x ↦ exoticKruskalPastMatrix G M x i j)
      exoticKruskalPastDomain := by
  have hr := contDiffOn_kruskalImplicitRadius G M (s := exoticKruskalPastDomain) fun _ hx ↦ hx.2.1
  refine contDiffOn_diag_matrix exoticKruskalPastDomain _ fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hr.pow 2
  · exact (hr.pow 2).mul (((Real.contDiff_sin.comp (contDiff_coord4 2)).pow 2).contDiffOn)

/-- Smooth reduced `(0, 2)` bilinear form `r² (dθ² + sin² θ dφ²)` on `exoticKruskalPastDomain`
(`T < -1`). -/
def exoticKruskalPastBilin (G M : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ);
      ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      fun x : exoticKruskalPastDomain ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ⟯ :=
  coordBilin4 exoticKruskalPastDomain (exoticKruskalPastMatrix G M)
    (contDiffOn_exoticKruskalPastMatrix G M)

/-- Pointwise evaluation of `exoticKruskalPastBilin` in `(T, R, θ, φ)` tangent coordinates. -/
theorem exoticKruskalPastBilin_apply (G M : ℝ) (x : exoticKruskalPastDomain)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exoticKruskalPastBilin G M x u v =
      let u' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u
      let v' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v
      let r : ℝ := kruskalImplicitRadius G M (x.1 0) (x.1 1)
      r ^ 2 * u' 2 * v' 2 + r ^ 2 * Real.sin (x.1 2) ^ 2 * u' 3 * v' 3 := by
  rw [exoticKruskalPastBilin, coordBilin4_apply]
  simp [exoticKruskalPastMatrix, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

/-- Tangent subspace `Span{∂_T, ∂_R}` annihilated by the `T < -1` reduced metric. -/
def exoticKruskalTRSubspace (x : exoticKruskalPastDomain) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Submodule.span ℝ
    {coordFrameVec exoticKruskalPastDomain x 0, coordFrameVec exoticKruskalPastDomain x 1}

/-- Angular 2-sphere tangent subspace `Span{∂_θ, ∂_φ}` on `exoticKruskalPastDomain`. -/
def exoticKruskalAngularSubspace (x : exoticKruskalPastDomain) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Submodule.span ℝ
    {coordFrameVec exoticKruskalPastDomain x 2, coordFrameVec exoticKruskalPastDomain x 3}

/-- Exact identification of the kernel of `exoticKruskalPastBilin` with `Span{∂_T, ∂_R}`. -/
theorem ker_exoticKruskalPastBilin_eq_span {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    (x : exoticKruskalPastDomain) :
    LinearMap.ker (exoticKruskalPastBilin G M x).toBilinForm = exoticKruskalTRSubspace x := by
  let b := coordBasis exoticKruskalPastDomain x
  have hr_pos := kruskalImplicitRadius_pos hG hM x.2.2.1
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2
  have heval (i j : Fin 4) :
      exoticKruskalPastBilin G M x (b i) (b j) = exoticKruskalPastMatrix G M x.1 i j := by
    dsimp only [b]
    rw [coordBasis_apply, coordBasis_apply, exoticKruskalPastBilin, coordBilin4_coordFrameVec]
  ext u
  rw [LinearMap.mem_ker]
  constructor
  · intro hu
    have hu_sum : u = ∑ i : Fin 4, (b.repr u i) • b i := (b.sum_repr u).symm
    have hcoeff (k : Fin 4) :
        exoticKruskalPastBilin G M x u (b k) =
          (b.repr u k) * exoticKruskalPastMatrix G M x.1 k k := by
      conv_lhs => rw [hu_sum]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heval, exoticKruskalPastMatrix]
      fin_cases k <;> simp [Matrix.diagonal_apply]
    have hu2 : b.repr u 2 = 0 := by
      have h0 : exoticKruskalPastBilin G M x u (b 2) = 0 := LinearMap.congr_fun hu (b 2)
      rw [hcoeff 2] at h0
      simpa [exoticKruskalPastMatrix, (sq_pos_of_pos hr_pos).ne'] using h0
    have hu3 : b.repr u 3 = 0 := by
      have h0 : exoticKruskalPastBilin G M x u (b 3) = 0 := LinearMap.congr_fun hu (b 3)
      rw [hcoeff 3] at h0
      simpa [exoticKruskalPastMatrix, (sq_pos_of_pos hr_pos).ne', (sq_pos_of_pos hsin_pos).ne']
        using h0
    rw [hu_sum, Fin.sum_univ_four, hu2, hu3, zero_smul, zero_smul, add_zero, add_zero]
    dsimp only [b]; rw [coordBasis_apply, coordBasis_apply]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hu
    ext v
    change exoticKruskalPastBilin G M x u v = 0
    have hmem : ∀ w ∈ ({coordFrameVec exoticKruskalPastDomain x 0,
        coordFrameVec exoticKruskalPastDomain x 1} : Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)),
        exoticKruskalPastBilin G M x w v = 0 := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · rw [exoticKruskalPastBilin_apply]; dsimp only
        rw [tangentSpaceOpenEquiv_coordFrameVec]; simp
      · rw [Set.mem_singleton_iff.mp hw', exoticKruskalPastBilin_apply]; dsimp only
        rw [tangentSpaceOpenEquiv_coordFrameVec]; simp
    exact Submodule.span_induction hmem (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun _ _ _ h1 ↦ by simp [h1]) hu

/-- The kernel of `exoticKruskalPastBilin` has dimension `2` (`∂_T` and `∂_R` are degenerate). -/
theorem finrank_ker_exoticKruskalPastBilin {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    (x : exoticKruskalPastDomain) :
    Module.finrank ℝ (LinearMap.ker (exoticKruskalPastBilin G M x).toBilinForm) = 2 := by
  rw [ker_exoticKruskalPastBilin_eq_span hG hM x]
  let b := coordBasis exoticKruskalPastDomain x
  let idx : Fin 2 → Fin 4 := ![0, 1]
  have hli : LinearIndependent ℝ (b ∘ idx) := b.linearIndependent.comp idx (by decide)
  have hrange : Set.range (b ∘ idx) =
      {coordFrameVec exoticKruskalPastDomain x 0, coordFrameVec exoticKruskalPastDomain x 1} := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Fin.exists_fin_two, idx, Matrix.cons_val_zero,
      Matrix.cons_val_one, b, coordBasis_apply, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  unfold exoticKruskalTRSubspace
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- The angular subspace `Span{∂_θ, ∂_φ}` has dimension `2` and `exoticKruskalPastBilin` restricts
to a strictly positive-definite (Riemannian rank-2) inner product on `Span{∂_θ, ∂_φ}`. -/
theorem exoticKruskalPastBilin_riemannian_on_angular {G M : ℝ} (hG : 0 < G) (hM : 0 < M)
    (x : exoticKruskalPastDomain) :
    Module.finrank ℝ (exoticKruskalAngularSubspace x) = 2 ∧
      ∀ v ∈ exoticKruskalAngularSubspace x, v ≠ 0 →
        0 < exoticKruskalPastBilin G M x v v := by
  let b := coordBasis exoticKruskalPastDomain x
  let idx : Fin 2 → Fin 4 := ![2, 3]
  have hli : LinearIndependent ℝ (b ∘ idx) := b.linearIndependent.comp idx (by decide)
  have hrange : Set.range (b ∘ idx) =
      {coordFrameVec exoticKruskalPastDomain x 2, coordFrameVec exoticKruskalPastDomain x 3} := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Fin.exists_fin_two, idx, Matrix.cons_val_zero,
      Matrix.cons_val_one, b, coordBasis_apply, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  refine ⟨by unfold exoticKruskalAngularSubspace; rw [← hrange, finrank_span_eq_card hli,
    Fintype.card_fin], ?_⟩
  intro v hv hv_ne
  rw [exoticKruskalAngularSubspace, Submodule.mem_span_pair] at hv
  rcases hv with ⟨a, c, rfl⟩
  have hac_ne : a ≠ 0 ∨ c ≠ 0 := by
    by_cases ha : a = 0
    · exact Or.inr fun hc ↦ hv_ne (by simp [ha, hc])
    · exact Or.inl ha
  have hr_pos := kruskalImplicitRadius_pos hG hM x.2.2.1
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2
  have heval : exoticKruskalPastBilin G M x
      (a • coordFrameVec exoticKruskalPastDomain x 2 +
        c • coordFrameVec exoticKruskalPastDomain x 3)
      (a • coordFrameVec exoticKruskalPastDomain x 2 +
        c • coordFrameVec exoticKruskalPastDomain x 3) =
      a ^ 2 * kruskalImplicitRadius G M (x.1 0) (x.1 1) ^ 2 +
        c ^ 2 * (kruskalImplicitRadius G M (x.1 0) (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2) := by
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, exoticKruskalPastBilin, coordBilin4_coordFrameVec, exoticKruskalPastMatrix,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, (by decide : (2 : Fin 4) ≠ 3),
      (by decide : (3 : Fin 4) ≠ 2), Matrix.cons_val]
    ring
  rw [heval]
  rcases hac_ne with ha | hc
  · nlinarith [mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hr_pos),
      mul_nonneg (sq_nonneg c)
        (mul_nonneg (sq_nonneg (kruskalImplicitRadius G M (x.1 0) (x.1 1)))
          (sq_nonneg (Real.sin (x.1 2))))]
  · nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (kruskalImplicitRadius G M (x.1 0) (x.1 1))),
      mul_pos (sq_pos_of_ne_zero hc) (mul_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hsin_pos))]

/-- Spacetime diagram geometry: the future `r = 0` singularity hyperbola (`T > 0`, `T² - R² = 1`)
satisfies `1 ≤ T` (`1 ≤ ⌊T⌋`), whereas the past `r = 0` singularity hyperbola (`T < 0`,
`T² - R² = 1`) satisfies `T ≤ -1`, and strictly `T < -1` (`⌊T⌋ < -1`) for every `R ≠ 0`. -/
theorem exoticKruskal_singularity_hyperbolas (T R : ℝ) (hTR : T ^ 2 - R ^ 2 = 1) :
    (0 < T → 1 ≤ T ∧ (1 : ℤ) ≤ ⌊T⌋) ∧
      (T < 0 → T ≤ -1 ∧ (R ≠ 0 → T < -1 ∧ ⌊T⌋ < -1)) := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · have h1 : 1 ≤ T := by nlinarith [sq_nonneg R]
    exact ⟨h1, Int.le_floor.mpr (by simpa using h1)⟩
  · refine ⟨by nlinarith [sq_nonneg R], fun hR ↦ ?_⟩
    have hlt : T < -1 := by nlinarith [sq_pos_of_ne_zero hR]
    exact ⟨hlt, Int.floor_lt.mpr (by simpa using hlt)⟩

end ExoticKruskalTR

/-! ### 4. Pullback of Exotic Kruskal Metric to Exterior `(t, r)` Coordinates -/

section ExteriorPullback

private lemma hasDerivAt_kruskalAmplitude {G m r : ℝ} (hG : 0 < G) (hm : 0 < m)
    (hr : 2 * G * m < r) :
    HasDerivAt (fun r' : ℝ ↦ Real.sqrt (r' / (2 * G * m) - 1) * Real.exp (r' / (4 * G * m)))
      (r * Real.exp (r / (4 * G * m)) /
        (8 * G ^ 2 * m ^ 2 * Real.sqrt (r / (2 * G * m) - 1))) r := by
  have h2Gm : 0 < 2 * G * m := mul_pos (mul_pos two_pos hG) hm
  have hrad_pos : 0 < r / (2 * G * m) - 1 := sub_pos.mpr ((one_lt_div h2Gm).mpr hr)
  have hlin1 : HasDerivAt (fun r' : ℝ ↦ r' / (2 * G * m) - 1) (1 / (2 * G * m)) r := by
    simpa using ((hasDerivAt_id' r).div_const (2 * G * m)).sub_const 1
  have hsqrt := hlin1.sqrt hrad_pos.ne'
  have hlin2 : HasDerivAt (fun r' : ℝ ↦ r' / (4 * G * m)) (1 / (4 * G * m)) r := by
    simpa using (hasDerivAt_id' r).div_const (4 * G * m)
  convert hsqrt.mul hlin2.exp using 1
  set S : ℝ := Real.sqrt (r / (2 * G * m) - 1)
  set E4 : ℝ := Real.exp (r / (4 * G * m))
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hr_eq : r = 2 * G * m * S ^ 2 + 2 * G * m := by
    have hS_sq : S ^ 2 = r / (2 * G * m) - 1 := Real.sq_sqrt hrad_pos.le
    have hpoly : 2 * G * m * S ^ 2 = r - 2 * G * m := by rw [hS_sq]; field_simp [hG.ne', hm.ne']
    linarith
  field_simp [hG.ne', hm.ne', hS_ne]
  rw [hr_eq]
  ring

/-- Partial derivative `∂_t T` of `kruskalT` on `r > 2 G m`. -/
theorem hasDerivAt_kruskalT_t (G m t r : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ kruskalT G m t' r)
      (Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) *
        Real.cosh (t / (4 * G * m)) / (4 * G * m)) t := by
  unfold kruskalT
  have hlin : HasDerivAt (fun t' : ℝ ↦ t' / (4 * G * m)) (1 / (4 * G * m)) t := by
    simpa using (hasDerivAt_id' t).div_const (4 * G * m)
  convert hlin.sinh.const_mul
    (Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m))) using 1
  ring

/-- Partial derivative `∂_t R` of `kruskalR` on `r > 2 G m`. -/
theorem hasDerivAt_kruskalR_t (G m t r : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ kruskalR G m t' r)
      (Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m)) *
        Real.sinh (t / (4 * G * m)) / (4 * G * m)) t := by
  unfold kruskalR
  have hlin : HasDerivAt (fun t' : ℝ ↦ t' / (4 * G * m)) (1 / (4 * G * m)) t := by
    simpa using (hasDerivAt_id' t).div_const (4 * G * m)
  convert hlin.cosh.const_mul
    (Real.sqrt (r / (2 * G * m) - 1) * Real.exp (r / (4 * G * m))) using 1
  ring

/-- Partial derivative `∂_r T` of `kruskalT` on `r > 2 G m`. -/
theorem hasDerivAt_kruskalT_r {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    HasDerivAt (fun r' : ℝ ↦ kruskalT G m t r')
      (r * Real.exp (r / (4 * G * m)) * Real.sinh (t / (4 * G * m)) /
        (8 * G ^ 2 * m ^ 2 * Real.sqrt (r / (2 * G * m) - 1))) r := by
  unfold kruskalT
  convert (hasDerivAt_kruskalAmplitude hG hm hr).mul_const (Real.sinh (t / (4 * G * m))) using 1
  ring

/-- Partial derivative `∂_r R` of `kruskalR` on `r > 2 G m`. -/
theorem hasDerivAt_kruskalR_r {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    HasDerivAt (fun r' : ℝ ↦ kruskalR G m t r')
      (r * Real.exp (r / (4 * G * m)) * Real.cosh (t / (4 * G * m)) /
        (8 * G ^ 2 * m ^ 2 * Real.sqrt (r / (2 * G * m) - 1))) r := by
  unfold kruskalR
  convert (hasDerivAt_kruskalAmplitude hG hm hr).mul_const (Real.cosh (t / (4 * G * m))) using 1
  ring

/-- Exact `dt²` pullback coefficient `-(∂_t T)² + (∂_t R)²` on `r > 2 G m`. -/
theorem kruskal_pullback_tt {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    -(deriv (fun t' : ℝ ↦ kruskalT G m t' r) t) ^ 2 +
        (deriv (fun t' : ℝ ↦ kruskalR G m t' r) t) ^ 2 =
      (2 * G * m - r) * Real.exp (r / (2 * G * m)) / (32 * G ^ 3 * m ^ 3) := by
  have h2Gm : 0 < 2 * G * m := mul_pos (mul_pos two_pos hG) hm
  have hrad : 0 ≤ r / (2 * G * m) - 1 := (sub_pos.mpr ((one_lt_div h2Gm).mpr hr)).le
  rw [(hasDerivAt_kruskalT_t G m t r).deriv, (hasDerivAt_kruskalR_t G m t r).deriv]
  set S : ℝ := Real.sqrt (r / (2 * G * m) - 1)
  set E4 : ℝ := Real.exp (r / (4 * G * m))
  set E2 : ℝ := Real.exp (r / (2 * G * m))
  set Ch : ℝ := Real.cosh (t / (4 * G * m))
  set Sh : ℝ := Real.sinh (t / (4 * G * m))
  have hE : E4 ^ 2 = E2 := by
    dsimp only [E4, E2]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hCh : Ch ^ 2 = Sh ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq (t / (4 * G * m))]
  have hr_eq : r = 2 * G * m * S ^ 2 + 2 * G * m := by
    have hsq : S ^ 2 = r / (2 * G * m) - 1 := Real.sq_sqrt hrad
    have hpoly : 2 * G * m * S ^ 2 = r - 2 * G * m := by rw [hsq]; field_simp [hG.ne', hm.ne']
    linarith
  field_simp [hG.ne', hm.ne']
  rw [hE, hCh, hr_eq]
  ring

/-- Exact vanishing of the off-diagonal `dt dr` pullback coefficient
`-(∂_t T)(∂_r T) + (∂_t R)(∂_r R) = 0` on `r > 2 G m`. -/
theorem kruskal_pullback_tr {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    -(deriv (fun t' : ℝ ↦ kruskalT G m t' r) t) * (deriv (fun r' : ℝ ↦ kruskalT G m t r') r) +
        (deriv (fun t' : ℝ ↦ kruskalR G m t' r) t) * (deriv (fun r' : ℝ ↦ kruskalR G m t r') r) =
      0 := by
  rw [(hasDerivAt_kruskalT_t G m t r).deriv, (hasDerivAt_kruskalR_t G m t r).deriv,
    (hasDerivAt_kruskalT_r hG hm t hr).deriv, (hasDerivAt_kruskalR_r hG hm t hr).deriv]
  ring

/-- Exact `dr²` pullback coefficient `-(∂_r T)² + (∂_r R)²` on `r > 2 G m`. -/
theorem kruskal_pullback_rr {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    -(deriv (fun r' : ℝ ↦ kruskalT G m t r') r) ^ 2 +
        (deriv (fun r' : ℝ ↦ kruskalR G m t r') r) ^ 2 =
      r ^ 2 * Real.exp (r / (2 * G * m)) / (32 * G ^ 3 * m ^ 3 * (r - 2 * G * m)) := by
  have h2Gm : 0 < 2 * G * m := mul_pos (mul_pos two_pos hG) hm
  have hrad_pos : 0 < r / (2 * G * m) - 1 := sub_pos.mpr ((one_lt_div h2Gm).mpr hr)
  have hr_sub_ne : r - 2 * G * m ≠ 0 := sub_ne_zero.mpr hr.ne'
  rw [(hasDerivAt_kruskalT_r hG hm t hr).deriv, (hasDerivAt_kruskalR_r hG hm t hr).deriv]
  set S : ℝ := Real.sqrt (r / (2 * G * m) - 1)
  set E4 : ℝ := Real.exp (r / (4 * G * m))
  set E2 : ℝ := Real.exp (r / (2 * G * m))
  set Ch : ℝ := Real.cosh (t / (4 * G * m))
  set Sh : ℝ := Real.sinh (t / (4 * G * m))
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hE : E4 ^ 2 = E2 := by
    dsimp only [E4, E2]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hCh : Ch ^ 2 = Sh ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq (t / (4 * G * m))]
  have hr_eq : r = 2 * G * m * S ^ 2 + 2 * G * m := by
    have hsq : S ^ 2 = r / (2 * G * m) - 1 := Real.sq_sqrt hrad_pos.le
    have hpoly : 2 * G * m * S ^ 2 = r - 2 * G * m := by rw [hsq]; field_simp [hG.ne', hm.ne']
    linarith
  field_simp [hG.ne', hm.ne', hS_ne, hr_sub_ne]
  rw [hE, hCh, hr_eq]
  field_simp [hG.ne', hm.ne', hS_ne]
  ring

/-- Pulling back the original Kruskal `(T, R)` conformal factor
`(32 G³ m³ / r) exp(-r / (2 G m))` recovers the exact Schwarzschild `(t, r)` coefficients. -/
theorem originalKruskal_pullback_eq_schwarzschild {G m : ℝ} (hG : 0 < G) (hm : 0 < m) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    ((32 * G ^ 3 * m ^ 3 / r) * Real.exp (-(r / (2 * G * m)))) *
        (-(deriv (fun t' : ℝ ↦ kruskalT G m t' r) t) ^ 2 +
          (deriv (fun t' : ℝ ↦ kruskalR G m t' r) t) ^ 2) = -(1 - 2 * G * m / r) ∧
      ((32 * G ^ 3 * m ^ 3 / r) * Real.exp (-(r / (2 * G * m)))) *
        (-(deriv (fun r' : ℝ ↦ kruskalT G m t r') r) ^ 2 +
          (deriv (fun r' : ℝ ↦ kruskalR G m t r') r) ^ 2) = (1 - 2 * G * m / r)⁻¹ := by
  have hr_pos : 0 < r := (mul_pos (mul_pos two_pos hG) hm).trans hr
  have hr_sub_ne : r - 2 * G * m ≠ 0 := sub_ne_zero.mpr hr.ne'
  have h1m : 1 - 2 * G * m / r = (r - 2 * G * m) / r := by field_simp [hr_pos.ne']
  rw [kruskal_pullback_tt hG hm t hr, kruskal_pullback_rr hG hm t hr, h1m, Real.exp_neg]
  have hexp_ne : Real.exp (r / (2 * G * m)) ≠ 0 := Real.exp_ne_zero _
  constructor
  · field_simp [hG.ne', hm.ne', hr_pos.ne', hexp_ne]; ring
  · field_simp [hG.ne', hm.ne', hr_pos.ne', hr_sub_ne, hexp_ne]

/-- Exact `g_{tt}` coefficient obtained by pulling back `((16 G² m²) / b) (-dT² + dR²)` to
exterior `(t, r)` coordinates. -/
def exoticKruskalPullback_gtt (G m b r : ℝ) : ℝ :=
  (r * Real.exp (r / (2 * G * m)) / (G * m * b)) * ((2 * G * m / r - 1) / 2)

/-- Exact `g_{rr}` coefficient obtained by pulling back `((16 G² m²) / b) (-dT² + dR²)` to
exterior `(t, r)` coordinates. -/
def exoticKruskalPullback_grr (G m b r : ℝ) : ℝ :=
  -(r * Real.exp (r / (2 * G * m)) / (G * m * b)) * ((1 / 2) * (2 * G * m / r - 1)⁻¹)

/-- Exact evaluation of the Exotic Kruskal `(t, r)` pullback along `(t, r) ↦ (T, R)`. -/
theorem exoticKruskal_pullback_eq {G m b : ℝ} (hG : 0 < G) (hm : 0 < m) (hb : b ≠ 0) (t : ℝ)
    {r : ℝ} (hr : 2 * G * m < r) :
    ((16 * G ^ 2 * m ^ 2) / b) *
        (-(deriv (fun t' : ℝ ↦ kruskalT G m t' r) t) ^ 2 +
          (deriv (fun t' : ℝ ↦ kruskalR G m t' r) t) ^ 2) = exoticKruskalPullback_gtt G m b r ∧
      ((16 * G ^ 2 * m ^ 2) / b) *
        (-(deriv (fun r' : ℝ ↦ kruskalT G m t r') r) ^ 2 +
          (deriv (fun r' : ℝ ↦ kruskalR G m t r') r) ^ 2) = exoticKruskalPullback_grr G m b r ∧
      exoticKruskalPullback_grr G m b r =
        r ^ 2 * Real.exp (r / (2 * G * m)) / (2 * G * m * b * (r - 2 * G * m)) := by
  have hr_pos : 0 < r := (mul_pos (mul_pos two_pos hG) hm).trans hr
  have hr_sub_ne : r - 2 * G * m ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hsub : 2 * G * m / r - 1 = -(r - 2 * G * m) / r := by field_simp [hr_pos.ne']; ring
  rw [kruskal_pullback_tt hG hm t hr, kruskal_pullback_rr hG hm t hr]
  unfold exoticKruskalPullback_gtt exoticKruskalPullback_grr
  rw [hsub]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hG.ne', hm.ne', hb, hr_pos.ne']; ring
  · field_simp [hG.ne', hm.ne', hb, hr_pos.ne', hr_sub_ne]; ring
  · field_simp [hG.ne', hm.ne', hb, hr_pos.ne', hr_sub_ne]

/-- Displayed `g_{tt}` component in the source paper's `(t, r)` Exotic Kruskal formula. -/
def exoticKruskalPaperExterior_gtt (G m b r : ℝ) : ℝ :=
  (r * Real.exp (r / (2 * G * m)) / (G * m * b)) * (2 * G * m / r - 1)

/-- Displayed `g_{rr}` component in the source paper's `(t, r)` Exotic Kruskal formula. -/
def exoticKruskalPaperExterior_grr (G m b r : ℝ) : ℝ :=
  -(r * Real.exp (r / (2 * G * m)) / (G * m * b)) *
    ((1 / 8) * (32 * m ^ 2 * r⁻¹ + 12 * m + r) * (2 * G * m / r - 1)⁻¹)

/-- Explicit discrepancy between the exact `(t, r)` pullback of the Exotic Kruskal metric and the
source paper's displayed `(t, r)` formula: `g_{tt}` differs everywhere in the exterior domain by a
factor of `2`, and both `g_{tt}` and `g_{rr}` disagree at `(G, m, b, r) = (1, 1, 1, 4)`. -/
theorem exoticKruskal_pullback_ne_paper_eq333 :
    (∀ G m b r : ℝ, 0 < G → 0 < m → b ≠ 0 → 2 * G * m < r →
        exoticKruskalPullback_gtt G m b r ≠ exoticKruskalPaperExterior_gtt G m b r) ∧
      2 * (1 : ℝ) * 1 < 4 ∧
      exoticKruskalPullback_gtt 1 1 1 4 ≠ exoticKruskalPaperExterior_gtt 1 1 1 4 ∧
      exoticKruskalPullback_grr 1 1 1 4 ≠ exoticKruskalPaperExterior_grr 1 1 1 4 := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro G m b r hG hm hb hr
    have hr_pos : 0 < r := (mul_pos (mul_pos two_pos hG) hm).trans hr
    have hpref_ne : r * Real.exp (r / (2 * G * m)) / (G * m * b) ≠ 0 :=
      div_ne_zero (mul_ne_zero hr_pos.ne' (Real.exp_ne_zero _))
        (mul_ne_zero (mul_ne_zero hG.ne' hm.ne') hb)
    have hfac_ne : 2 * G * m / r - 1 ≠ 0 := (sub_neg.mpr ((div_lt_one hr_pos).mpr hr)).ne
    unfold exoticKruskalPullback_gtt exoticKruskalPaperExterior_gtt
    intro heq
    have h2 : (2 * G * m / r - 1) / 2 = 2 * G * m / r - 1 := mul_left_cancel₀ hpref_ne heq
    exact hfac_ne (by linarith)
  · unfold exoticKruskalPullback_gtt exoticKruskalPaperExterior_gtt
    have hexp : Real.exp ((4 : ℝ) / (2 * 1 * 1)) ≠ 0 := Real.exp_ne_zero _
    intro h
    have h1 : (-1 : ℝ) * Real.exp ((4 : ℝ) / (2 * 1 * 1)) =
        (-2 : ℝ) * Real.exp ((4 : ℝ) / (2 * 1 * 1)) := by linarith
    have h2 := mul_right_cancel₀ hexp h1
    norm_num at h2
  · unfold exoticKruskalPullback_grr exoticKruskalPaperExterior_grr
    have hexp : Real.exp ((4 : ℝ) / (2 * 1 * 1)) ≠ 0 := Real.exp_ne_zero _
    intro h
    have h1 : (4 : ℝ) * Real.exp ((4 : ℝ) / (2 * 1 * 1)) =
        (24 : ℝ) * Real.exp ((4 : ℝ) / (2 * 1 * 1)) := by linarith
    have h2 := mul_right_cancel₀ hexp h1
    norm_num at h2

end ExteriorPullback

end

end Papers.arxiv_2109_00477
