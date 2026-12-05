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

public import Papers.arxiv_2103_13249.Eigenmodes
public import Papers.arxiv_2103_13249.KarhunenLoeveProcesses

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Fredholm Integral Equations, Spectral Completeness, and `L²([0, 1])` Hilbert Bases

Formalization of the Fredholm integral equations, spectral completeness (`(ker T_K)ᗮ` spanning,
integral-operator kernel characterizations, and `L²([0, 1])` orthonormal Hilbert bases), and the
`j = 2` typographical note for `f_j^τ` in Uwe Hassler and Mehdi Hosseinkouchack, *New Proofs of the
Basel Problem using Stochastic Processes* (`arXiv:2103.13249v1`, `Basel13.tex`, Section 4, lines
132–137 and 164–178, and Section 5, lines 199–200).

## Main declarations

* **Fredholm integral equations and projection identities**:
  `Papers.arxiv_2103_13249.integral_demeanedWienerKernel_mul`,
  `Papers.arxiv_2103_13249.integral_detrendedWienerKernel_mul`,
  `Papers.arxiv_2103_13249.fredholm_wienerEigenfun`,
  `Papers.arxiv_2103_13249.fredholm_demeanedEigenfun`,
  `Papers.arxiv_2103_13249.fredholm_detrendedEigenfun`,
  `Papers.arxiv_2103_13249.fredholm_bridgeEigenfun`.
* **Source erratum counterexample (`Basel13.tex`, lines 174–177)**:
  `Papers.arxiv_2103_13249.literalDetrendedModeTwo`,
  `Papers.arxiv_2103_13249.integral_mul_literalDetrendedModeTwo_ne_zero`,
  `Papers.arxiv_2103_13249.not_fredholm_literalDetrendedModeTwo`,
  `Papers.arxiv_2103_13249.integral_sq_literalDetrendedModeTwo_ne_one`.
* **Spectral completeness, operator kernels, and `L²([0, 1])` Hilbert bases**:
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.eq_zero_of_hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero`,
  `Papers.arxiv_2103_13249.eq_zero_of_hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_iff`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_iff`,
  `Papers.arxiv_2103_13249.orthogonal_range_demeanedEigenfunMap`,
  `Papers.arxiv_2103_13249.orthogonal_range_detrendedEigenfunMap`,
  `Papers.arxiv_2103_13249.wienerHilbertBasis`,
  `Papers.arxiv_2103_13249.bridgeHilbertBasis`,
  `Papers.arxiv_2103_13249.demeanedCosineHilbertBasis`,
  `Papers.arxiv_2103_13249.detrendedLegendreHilbertBasis`.

## Source correspondence

* Section 4 (`Basel13.tex`, lines 132–137):
  `Papers.arxiv_2103_13249.fredholm_wienerEigenfun`,
  `Papers.arxiv_2103_13249.wienerHilbertBasis`.
* Section 4 Lemma (`Basel13.tex`, lines 164–178):
  `Papers.arxiv_2103_13249.fredholm_demeanedEigenfun`,
  `Papers.arxiv_2103_13249.fredholm_detrendedEigenfun`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.orthogonal_range_demeanedEigenfunMap`,
  `Papers.arxiv_2103_13249.orthogonal_range_detrendedEigenfunMap`,
  `Papers.arxiv_2103_13249.demeanedCosineHilbertBasis`,
  `Papers.arxiv_2103_13249.detrendedLegendreHilbertBasis`.
* Section 5 (`Basel13.tex`, lines 199–200):
  `Papers.arxiv_2103_13249.fredholm_bridgeEigenfun`,
  `Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero_of_ortho`,
  `Papers.arxiv_2103_13249.bridgeHilbertBasis`.

## Formalization Notes

In `Basel13.tex` lines 174–177, the display for $f_j^\tau(t)$ ($j = 2n$) and the inline reduction
for $\Lambda_j$ write $\lambda_j$ without the superscript $\tau$ where $\lambda_j^\tau$ is
intended. Section `ErratumCounterexample` below
(`Papers.arxiv_2103_13249.literalDetrendedModeTwo`,
`Papers.arxiv_2103_13249.not_fredholm_literalDetrendedModeTwo`,
`Papers.arxiv_2103_13249.integral_sq_literalDetrendedModeTwo_ne_one`) formally verifies on
`Papers.arxiv_2103_13249.detrendedWienerKernel` that the literal reading at $j = 2$ neither
satisfies the Fredholm equation for any $\lambda \in \mathbb{R}$ nor has unit $L^2([0, 1])$
norm.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13249

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real InnerProductSpace NNReal


/-! ### Section 1: Fredholm integral equations for the four covariance kernels -/

section FredholmEquations

/-- Orthogonal-projection representation of the `demeanedWienerKernel` integral operator on
mean-zero functions `f` continuous on `[0, 1]`. -/
theorem integral_demeanedWienerKernel_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf0 : ∫ s in (0 : ℝ)..1, f s = 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..1, demeanedWienerKernel s t * f s =
      minIntegral f t - ∫ u in (0 : ℝ)..1, minIntegral f u := by
  let c₀ : ℝ := -t + (1 / 2) * t ^ 2 + 1 / 3
  have hm : IntervalIntegrable (fun s : ℝ ↦ min s t * f s) volume 0 1 :=
    ((continuous_id.min continuous_const).continuousOn.mul hf).intervalIntegrable_of_Icc
      zero_le_one
  have hp1 : IntervalIntegrable (fun s : ℝ ↦ (s - s ^ 2 / 2) * f s) volume 0 1 :=
    ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).mul
      hf).intervalIntegrable_of_Icc zero_le_one
  have hp0 : IntervalIntegrable (fun s : ℝ ↦ c₀ * f s) volume 0 1 :=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc zero_le_one
  have heq : (fun s : ℝ ↦ demeanedWienerKernel s t * f s) =
      fun s ↦ (min s t * f s - (s - s ^ 2 / 2) * f s) + c₀ * f s := by
    ext s; simp only [demeanedWienerKernel_apply, c₀]; ring
  rw [heq, intervalIntegral.integral_add (hm.sub hp1) hp0,
    intervalIntegral.integral_sub hm hp1, intervalIntegral.integral_const_mul, hf0, mul_zero,
    add_zero, ← minIntegral_def, integral_minIntegral hf]

/-- Orthogonal-projection representation of the `detrendedWienerKernel` integral operator on
functions `f` continuous on `[0, 1]` and orthogonal to `1` and `s`. -/
theorem integral_detrendedWienerKernel_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf0 : ∫ s in (0 : ℝ)..1, f s = 0) (hf1 : ∫ s in (0 : ℝ)..1, s * f s = 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..1, detrendedWienerKernel s t * f s =
      minIntegral f t + (6 * t - 4) * (∫ u in (0 : ℝ)..1, minIntegral f u) +
        (6 - 12 * t) * (∫ u in (0 : ℝ)..1, u * minIntegral f u) := by
  let a₀ : ℝ := 6 * t - 4
  let a₁ : ℝ := 6 - 12 * t
  let c₀ : ℝ := -(11 / 10) * t + 2 * t ^ 2 - t ^ 3 + 2 / 15
  let c₁ : ℝ := -1 / 10 + (6 / 5) * t - 3 * t ^ 2 + 2 * t ^ 3
  have hm : IntervalIntegrable (fun s : ℝ ↦ min s t * f s) volume 0 1 :=
    ((continuous_id.min continuous_const).continuousOn.mul hf).intervalIntegrable_of_Icc
      zero_le_one
  have hq0 : IntervalIntegrable (fun s : ℝ ↦ a₀ * ((s - s ^ 2 / 2) * f s)) volume 0 1 :=
    (continuousOn_const.mul
      ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).mul
        hf)).intervalIntegrable_of_Icc zero_le_one
  have hq1 : IntervalIntegrable (fun s : ℝ ↦ a₁ * ((s / 2 - s ^ 3 / 6) * f s)) volume 0 1 :=
    (continuousOn_const.mul
      (((continuousOn_id.div_const 2).sub
        ((continuousOn_id.pow 3).div_const 6)).mul hf)).intervalIntegrable_of_Icc zero_le_one
  have hr0 : IntervalIntegrable (fun s : ℝ ↦ c₀ * f s) volume 0 1 :=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc zero_le_one
  have hr1 : IntervalIntegrable (fun s : ℝ ↦ c₁ * (s * f s)) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_id.mul hf)).intervalIntegrable_of_Icc zero_le_one
  have heq : (fun s : ℝ ↦ detrendedWienerKernel s t * f s) =
      fun s ↦ ((min s t * f s + a₀ * ((s - s ^ 2 / 2) * f s)) +
        a₁ * ((s / 2 - s ^ 3 / 6) * f s)) + (c₀ * f s + c₁ * (s * f s)) := by
    ext s; simp only [detrendedWienerKernel_apply, a₀, a₁, c₀, c₁]; ring
  rw [heq, intervalIntegral.integral_add ((hm.add hq0).add hq1) (hr0.add hr1),
    intervalIntegral.integral_add (hm.add hq0) hq1, intervalIntegral.integral_add hm hq0,
    intervalIntegral.integral_add hr0 hr1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hf0, hf1, mul_zero, mul_zero, add_zero, add_zero,
    ← minIntegral_def, integral_minIntegral hf, integral_mul_minIntegral hf]

/-- **Fredholm integral equation for standard Wiener eigenfunctions**:
`f_j(t) = λ_j ∫₀¹ k(s, t) f_j(s) ds` for all `j : ℕ+` and `t ∈ [0, 1]`. -/
theorem fredholm_wienerEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    wienerEigenfun j t =
      wienerEigenvalue j * ∫ s in (0 : ℝ)..1, wienerKernel s t * wienerEigenfun j s := by
  rw [show (∫ s in (0 : ℝ)..1, wienerKernel s t * wienerEigenfun j s) =
      minIntegral (wienerEigenfun j) t from by simp only [wienerKernel_apply, minIntegral_def],
    minIntegral_wienerEigenfun j ht, mul_div_cancel₀ _ (wienerEigenvalue_pos j).ne']

/-- **Fredholm integral equation for demeaned Wiener eigenfunctions**:
`f_j^μ(t) = λ_j^μ ∫₀¹ k^μ(s, t) f_j^μ(s) ds` for all `j : ℕ+` and `t ∈ [0, 1]`. -/
theorem fredholm_demeanedEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    demeanedEigenfun j t =
      demeanedEigenvalue j *
        ∫ s in (0 : ℝ)..1, demeanedWienerKernel s t * demeanedEigenfun j s := by
  rw [integral_demeanedWienerKernel_mul (continuous_demeanedEigenfun j).continuousOn
    (integral_demeanedEigenfun j) t, minIntegral_demeanedEigenfun j ht]
  have hint_u : (∫ u in (0 : ℝ)..1, minIntegral (demeanedEigenfun j) u) =
      ∫ u in (0 : ℝ)..1,
        (demeanedEigenfun j u / demeanedEigenvalue j - √2 / demeanedEigenvalue j) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; exact minIntegral_demeanedEigenfun j hu
  have hi1 : IntervalIntegrable (fun u ↦ demeanedEigenfun j u / demeanedEigenvalue j) volume 0 1 :=
    ((continuous_demeanedEigenfun j).div_const _).intervalIntegrable 0 1
  rw [hint_u, intervalIntegral.integral_sub hi1 intervalIntegrable_const,
    intervalIntegral.integral_div, integral_demeanedEigenfun j, zero_div,
    intervalIntegral.integral_const, sub_zero, one_smul]
  field_simp [(demeanedEigenvalue_pos j).ne']; ring

private lemma integral_unit_poly (a b c : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2) = a + b / 2 + c / 3 := by
  have hanti : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ a * u + b * u ^ 2 / 2 + c * u ^ 3 / 3) (a + b * x + c * x ^ 2) x :=
    fun x _ ↦ (((((hasDerivAt_id' x).const_mul a).add
      ((((hasDerivAt_id' x).pow 2).const_mul b).div_const 2)).add
      ((((hasDerivAt_id' x).pow 3).const_mul c).div_const 3))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((by fun_prop : Continuous fun x ↦ a + b * x + c * x ^ 2).intervalIntegrable 0 1)]; ring

/-- **Fredholm integral equation for detrended Wiener eigenfunctions**:
`f_j^τ(t) = λ_j^τ ∫₀¹ k^τ(s, t) f_j^τ(s) ds` for all `j : ℕ+` and `t ∈ [0, 1]`. -/
theorem fredholm_detrendedEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    detrendedEigenfun j t =
      detrendedEigenvalue j *
        ∫ s in (0 : ℝ)..1, detrendedWienerKernel s t * detrendedEigenfun j s := by
  obtain ⟨a, b, hab⟩ := exists_affine_minIntegral_detrendedEigenfun j
  rw [integral_detrendedWienerKernel_mul (continuous_detrendedEigenfun j).continuousOn
    (integral_detrendedEigenfun j) (integral_mul_detrendedEigenfun j) t, hab t ht]
  have hf_int : IntervalIntegrable (fun u ↦ detrendedEigenfun j u / detrendedEigenvalue j)
      volume 0 1 := ((continuous_detrendedEigenfun j).div_const _).intervalIntegrable 0 1
  have huf_int : IntervalIntegrable (fun u ↦ u * detrendedEigenfun j u / detrendedEigenvalue j)
      volume 0 1 :=
    ((continuous_id.mul (continuous_detrendedEigenfun j)).div_const _).intervalIntegrable 0 1
  have hM0 : (∫ u in (0 : ℝ)..1, minIntegral (detrendedEigenfun j) u) = a + b / 2 := by
    have hc : (∫ u in (0 : ℝ)..1, minIntegral (detrendedEigenfun j) u) =
        ∫ u in (0 : ℝ)..1,
          (detrendedEigenfun j u / detrendedEigenvalue j + (a + b * u + 0 * u ^ 2)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu; rw [hab u hu]; ring
    rw [hc, intervalIntegral.integral_add hf_int
        ((by fun_prop : Continuous fun u ↦ a + b * u + 0 * u ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_div, integral_detrendedEigenfun j, zero_div, zero_add,
      integral_unit_poly]; ring
  have hM1 : (∫ u in (0 : ℝ)..1, u * minIntegral (detrendedEigenfun j) u) = a / 2 + b / 3 := by
    have hc : (∫ u in (0 : ℝ)..1, u * minIntegral (detrendedEigenfun j) u) =
        ∫ u in (0 : ℝ)..1,
          (u * detrendedEigenfun j u / detrendedEigenvalue j + (0 + a * u + b * u ^ 2)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu; rw [hab u hu]; ring
    rw [hc, intervalIntegral.integral_add huf_int
        ((by fun_prop : Continuous fun u ↦ 0 + a * u + b * u ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_div, integral_mul_detrendedEigenfun j, zero_div, zero_add,
      integral_unit_poly]; ring
  rw [hM0, hM1]; field_simp [(detrendedEigenvalue_pos j).ne']; ring

/-- **Fredholm integral equation for Brownian bridge eigenfunctions**:
`bridgeEigenfun j t = bridgeEigenvalue j * ∫₀¹ bridgeKernel s t * bridgeEigenfun j s ds` on
`[0, 1]`. -/
theorem fredholm_bridgeEigenfun (j : ℕ+) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    bridgeEigenfun j t =
      bridgeEigenvalue j * ∫ s in (0 : ℝ)..1, bridgeKernel s t * bridgeEigenfun j s := by
  have hm : IntervalIntegrable (fun s : ℝ ↦ min s t * bridgeEigenfun j s) volume 0 1 :=
    ((continuous_id.min continuous_const).mul (continuous_bridgeEigenfun j)).intervalIntegrable 0 1
  have hp : IntervalIntegrable (fun s : ℝ ↦ t * (s * bridgeEigenfun j s)) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul (continuous_bridgeEigenfun j))).intervalIntegrable 0 1
  have heq : (fun s : ℝ ↦ bridgeKernel s t * bridgeEigenfun j s) =
      fun s ↦ min s t * bridgeEigenfun j s - t * (s * bridgeEigenfun j s) := by
    ext s; simp only [bridgeKernel_apply]; ring
  rw [heq, intervalIntegral.integral_sub hm hp, intervalIntegral.integral_const_mul,
    ← minIntegral_def, minIntegral_bridgeEigenfun j ht,
    mul_div_cancel₀ _ (bridgeEigenvalue_pos j).ne']

end FredholmEquations

/-! ### Section 2: Source erratum counterexample (`Basel13.tex`, lines 174–177) -/

section ErratumCounterexample

private lemma intervalIntegral_swap_unit_prod {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, K t s) =
      ∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..1, K t s) := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  let G : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun p ↦ K p.1.1 p.2.1, hK.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun p ↦ ⟨p.1.2, p.2.2⟩⟩
  have hint : Integrable G (μ.prod μ) :=
    G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun (t s : Set.Icc (0 : ℝ) 1) ↦ G (t, s)) hint
  rwa [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g := fun t : Set.Icc (0 : ℝ) 1 ↦ ∫ s : Set.Icc (0 : ℝ) 1, G (t, s) ∂μ)
      (g' := fun t ↦ ∫ s in (0 : ℝ)..1, K t s)
      (fun _ ↦ integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun _ ↦ rfl),
    integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g := fun s : Set.Icc (0 : ℝ) 1 ↦ ∫ t : Set.Icc (0 : ℝ) 1, G (t, s) ∂μ)
      (g' := fun s ↦ ∫ t in (0 : ℝ)..1, K t s)
      (fun _ ↦ integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun _ ↦ rfl)] at hswap

/-- Literal `j = 2` mode obtained by reading `\lambda_j` (without superscript `\tau`, i.e.
`wienerEigenvalue 2`) in `Basel13.tex` lines 175 and 177. -/
def literalDetrendedModeTwo (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((2 + 2) / 2 : ℕ) *
    √(2 * (Real.sin (√(wienerEigenvalue 2) / 2)) ^ (-2 : ℤ)) *
    Real.sin (√(wienerEigenvalue 2) * (t - 1 / 2))

/-- Definitional unfolding of `literalDetrendedModeTwo`. -/
theorem literalDetrendedModeTwo_def (t : ℝ) :
    literalDetrendedModeTwo t =
      (-1 : ℝ) ^ ((2 + 2) / 2 : ℕ) *
        √(2 * (Real.sin (√(wienerEigenvalue 2) / 2)) ^ (-2 : ℤ)) *
        Real.sin (√(wienerEigenvalue 2) * (t - 1 / 2)) := by rfl

/-- Closed form `literalDetrendedModeTwo t = 2 * sin((3π / 2) * (t - 1 / 2))`. -/
theorem literalDetrendedModeTwo_eq (t : ℝ) :
    literalDetrendedModeTwo t = 2 * Real.sin ((3 * π / 2) * (t - 1 / 2)) := by
  have hsq : √(wienerEigenvalue 2) = 3 * π / 2 := by rw [sqrt_wienerEigenvalue 2]; norm_num; ring
  have hsin : Real.sin ((3 * π / 2) / 2) = √2 / 2 := by
    rw [show (3 * π / 2) / 2 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hrad : 2 * (Real.sin ((3 * π / 2) / 2)) ^ (-2 : ℤ) = (2 : ℝ) ^ 2 := by
    rw [hsin, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_pow,
      Real.sq_sqrt zero_le_two]; norm_num
  rw [literalDetrendedModeTwo_def, hsq, hrad, Real.sqrt_sq zero_le_two]; norm_num

private lemma integral_weight_eq_zero_of_fredholm {K : ℝ → ℝ → ℝ} {w f : ℝ → ℝ} {lam : ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hKw : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, w t * K t s = 0)
    (heig : ∀ t ∈ Icc (0 : ℝ) 1, f t = lam * ∫ s in (0 : ℝ)..1, K t s * f s) :
    ∫ t in (0 : ℝ)..1, w t * f t = 0 := by
  have hc : (∫ t in (0 : ℝ)..1, w t * f t) =
      lam * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (w t * K t s) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [heig t ht, ← mul_assoc, mul_comm (w t) lam, mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hc, intervalIntegral_swap_unit_prod
    (((hw.comp continuous_fst.continuousOn fun _ hp ↦ (mem_prod.mp hp).1).mul hK).mul
      (hf.comp continuous_snd.continuousOn fun _ hp ↦ (mem_prod.mp hp).2))]
  have hz : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (w t * K t s) * f s) =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [intervalIntegral.integral_mul_const, hKw s hs, zero_mul]
  rw [hz, intervalIntegral.integral_zero, mul_zero]

/-- Every continuous Fredholm solution `f(t) = lam * ∫₀¹ k^τ(s, t) f(s) ds` on `[0, 1]` is
orthogonal to both constant and linear trends (`∫₀¹ f = 0` and `∫₀¹ t f(t) dt = 0`). -/
theorem integral_eq_zero_and_integral_mul_eq_zero_of_fredholm_detrendedWienerKernel
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {lam : ℝ}
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t = lam * ∫ s in (0 : ℝ)..1, detrendedWienerKernel s t * f s) :
    (∫ t in (0 : ℝ)..1, f t = 0) ∧ (∫ t in (0 : ℝ)..1, t * f t = 0) := by
  have hK : ContinuousOn (fun p : ℝ × ℝ ↦ detrendedWienerKernel p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    Continuous.continuousOn (by simp only [detrendedWienerKernel_apply]; fun_prop)
  have heig' : ∀ t ∈ Icc (0 : ℝ) 1,
      f t = lam * ∫ s in (0 : ℝ)..1, detrendedWienerKernel t s * f s := fun t ht ↦ by
    rw [heig t ht]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [detrendedWienerKernel_symm]
  refine ⟨?_, integral_weight_eq_zero_of_fredholm hK continuousOn_id hf
    (fun _ hs ↦ integral_mul_detrendedWienerKernel_eq_zero hs) heig'⟩
  simpa only [one_mul] using integral_weight_eq_zero_of_fredholm hK
    (continuousOn_const (c := (1 : ℝ))) hf
    (fun _ hs ↦ by simpa only [one_mul] using integral_detrendedWienerKernel_eq_zero hs) heig'

/-- `literalDetrendedModeTwo` fails linear-trend orthogonality:
`∫₀¹ t * literalDetrendedModeTwo t dt ≠ 0`. -/
theorem integral_mul_literalDetrendedModeTwo_ne_zero :
    ∫ t in (0 : ℝ)..1, t * literalDetrendedModeTwo t ≠ 0 := by
  let ω : ℝ := 3 * π / 2
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hω : 0 < ω := by dsimp [ω]; positivity
  let F : ℝ → ℝ := fun x ↦
    2 * (Real.sin (ω * (x - 1 / 2)) - x * ω * Real.cos (ω * (x - 1 / 2))) / ω ^ 2
  have hanti : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (t * (2 * Real.sin (ω * (t - 1 / 2)))) t := fun t _ ↦ by
    have hu : HasDerivAt (fun x : ℝ ↦ ω * (x - 1 / 2)) ω t :=
      (((hasDerivAt_id' t).sub_const (1 / 2)).const_mul ω).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x ↦ Real.sin (ω * (x - 1 / 2))) (ω * Real.cos (ω * (t - 1 / 2))) t :=
      ((Real.hasDerivAt_sin _).comp t hu).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ x * ω * Real.cos (ω * (x - 1 / 2)))
        (ω * Real.cos (ω * (t - 1 / 2)) - t * ω ^ 2 * Real.sin (ω * (t - 1 / 2))) t := by
      have hc0 : HasDerivAt (fun x ↦ ω * Real.cos (ω * (x - 1 / 2)))
          (-ω ^ 2 * Real.sin (ω * (t - 1 / 2))) t :=
        (((Real.hasDerivAt_cos _).comp t hu).const_mul ω).congr_deriv (by ring)
      exact (((hasDerivAt_id' t).mul hc0).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    exact (((h1.sub h2).const_mul 2).div_const (ω ^ 2)).congr_deriv (by field_simp [hω.ne']; ring)
  rw [intervalIntegral.integral_congr (fun t _ ↦ by rw [literalDetrendedModeTwo_eq]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((by fun_prop : Continuous fun t : ℝ ↦
        t * (2 * Real.sin (ω * (t - 1 / 2)))).intervalIntegrable 0 1)]
  have hval : F 1 - F 0 = √2 * (2 + 3 * π / 2) / ω ^ 2 := by
    dsimp [F, ω]
    rw [show 3 * π / 2 * (1 - 1 / 2) = π - π / 4 by ring,
      show 3 * π / 2 * (0 - 1 / 2) = -(π - π / 4) by ring, Real.sin_neg, Real.cos_neg,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  rw [hval]; positivity

/-- **Fredholm counterexample for `literalDetrendedModeTwo`**: there is no `lam : ℝ` for which
`literalDetrendedModeTwo` satisfies the Fredholm integral equation of `detrendedWienerKernel` on
`[0, 1]`. -/
theorem not_fredholm_literalDetrendedModeTwo :
    ¬ ∃ lam : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      literalDetrendedModeTwo t =
        lam * ∫ s in (0 : ℝ)..1, detrendedWienerKernel s t * literalDetrendedModeTwo s := by
  rintro ⟨lam, hlam⟩
  have hcont : ContinuousOn literalDetrendedModeTwo (Icc 0 1) := by
    rw [show literalDetrendedModeTwo = fun t ↦ 2 * Real.sin ((3 * π / 2) * (t - 1 / 2)) from
      funext literalDetrendedModeTwo_eq]; fun_prop
  exact integral_mul_literalDetrendedModeTwo_ne_zero
    (integral_eq_zero_and_integral_mul_eq_zero_of_fredholm_detrendedWienerKernel hcont hlam).2

/-- **Normalization counterexample for `literalDetrendedModeTwo`**:
`∫₀¹ (literalDetrendedModeTwo t)² dt ≠ 1`. -/
theorem integral_sq_literalDetrendedModeTwo_ne_one :
    ∫ t in (0 : ℝ)..1, (literalDetrendedModeTwo t) ^ 2 ≠ 1 := by
  let ω : ℝ := 3 * π / 2
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hω : 0 < ω := by dsimp [ω]; positivity
  let F : ℝ → ℝ := fun x ↦ 2 * x - Real.sin (2 * ω * (x - 1 / 2)) / ω
  have hanti : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((2 * Real.sin (ω * (t - 1 / 2))) ^ 2) t := fun t _ ↦ by
    have hu : HasDerivAt (fun x : ℝ ↦ 2 * ω * (x - 1 / 2)) (2 * ω) t :=
      (((hasDerivAt_id' t).sub_const (1 / 2)).const_mul (2 * ω)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t :=
      ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ Real.sin (2 * ω * (x - 1 / 2)) / ω)
        (2 * Real.cos (2 * ω * (t - 1 / 2))) t :=
      (((Real.hasDerivAt_sin _).comp t hu).div_const ω).congr_deriv (by field_simp [hω.ne'])
    refine (h1.sub h2).congr_deriv ?_
    have hcos2 : Real.cos (2 * ω * (t - 1 / 2)) = 1 - 2 * Real.sin (ω * (t - 1 / 2)) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (ω * (t - 1 / 2))
      rw [show 2 * ω * (t - 1 / 2) = 2 * (ω * (t - 1 / 2)) by ring, Real.cos_two_mul]; linarith
    rw [hcos2]; ring
  rw [intervalIntegral.integral_congr (fun t _ ↦ by rw [literalDetrendedModeTwo_eq]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((by fun_prop : Continuous fun t : ℝ ↦
        (2 * Real.sin (ω * (t - 1 / 2))) ^ 2).intervalIntegrable 0 1)]
  have hval : F 1 - F 0 = 2 + 2 / ω := by
    dsimp [F, ω]
    rw [show 2 * (3 * π / 2) * (1 - 1 / 2) = π + π / 2 by ring,
      show 2 * (3 * π / 2) * (0 - 1 / 2) = -(π + π / 2) by ring, Real.sin_neg, Real.sin_add,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    field_simp [hpi.ne']; ring
  rw [hval]
  have hpos : 0 < 2 / ω := by positivity
  linarith

end ErratumCounterexample

/-! ### Section 3: Spectral completeness (`hspan`) and the Wiener `L²([0, 1])` Hilbert basis -/

section SpectralCompleteness

private lemma hspan_of_eigenmode_classification
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun a b ↦ K (x a, x b)).PosSemidef)
    (hK : ∀ s t : Set.Icc (0 : ℝ) 1, K (s, t) = K' s t)
    {f : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ)} {f' : ℕ+ → ℝ → ℝ}
    (hf : ∀ (j : ℕ+) (t : Set.Icc (0 : ℝ) 1), f j t = f' j t)
    (hclass : ∀ (g : ℝ → ℝ) (ω : ℝ), ContinuousOn g (Set.Icc 0 1) →
      (∃ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0) → 0 < ω →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g t = ω ^ 2 * ∫ s in (0 : ℝ)..1, K' t s * g s) →
      ∃ (j : ℕ+) (c : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = c * f' j t)
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
    (hu : ∀ j : ℕ+,
      ⟪(f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  have := isOpenPosMeasure_comap_subtype_Icc (a := (0 : ℝ)) (b := 1) zero_lt_one
  obtain ⟨ι_m, _, ν, φ, hν_pos, horth_m, heig_m, hspan_m, -⟩ :=
    exists_countable_mercer_expansion (μ := μ) hK_psd
  refine hspan_m u fun i ↦ ?_
  let g : ℝ → ℝ := fun x ↦
    φ i ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_sub (t : Set.Icc (0 : ℝ) 1) : g t.1 = φ i t := by
    dsimp [g]; congr 1; ext; simp [min_eq_right t.2.2, max_eq_right t.2.1]
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((φ i).continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn
  have hg_ne : ∃ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := by
    by_contra! hzero
    have hφ0 : φ i = 0 := by ext t; rw [← hg_sub t, hzero t.1 t.2, ContinuousMap.zero_apply]
    have hnorm : ‖(φ i).toLp 2 μ ℝ‖ = 1 := horth_m.1 i
    rw [hφ0, map_zero, norm_zero] at hnorm; exact zero_ne_one hnorm
  let ω : ℝ := √((ν i)⁻¹)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (inv_pos.mpr (hν_pos i))
  have hfeq : ∀ t ∈ Icc (0 : ℝ) 1, g t = ω ^ 2 * ∫ s in (0 : ℝ)..1, K' t s * g s := fun t ht ↦ by
    have hm := heig_m i ⟨t, ht⟩
    rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g' := fun s ↦ K' t s * g s) (fun y ↦ by rw [hK, hg_sub y]), ← hg_sub ⟨t, ht⟩] at hm
    rw [Real.sq_sqrt (inv_nonneg.mpr (hν_pos i).le), hm, inv_mul_cancel_left₀ (hν_pos i).ne']
  obtain ⟨j, c, hgj⟩ := hclass g ω hg_cont hg_ne hω_pos hfeq
  have hφ_eq : φ i = c • f j := by
    ext t; rw [← hg_sub t, hgj t.1 t.2, ContinuousMap.smul_apply, smul_eq_mul, hf j t]
  rw [hφ_eq, map_smul, inner_smul_left, RCLike.conj_to_real, hu j, mul_zero]

private lemma eq_cos_add_sin_zero_of_hasDerivWithinAt_Icc {g g' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t)
    (hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g' (-ω ^ 2 * g t) (Set.Icc 0 1) t) :
    ∃ C D : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g t = C * Real.cos (ω * t) + D * Real.sin (ω * t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        g' t = -ω * C * Real.sin (ω * t) + ω * D * Real.cos (ω * t)) := by
  obtain ⟨A, B, hgAB, hg'AB⟩ := eq_cos_add_sin_of_hasDerivWithinAt_Icc hω hg hg'
  refine ⟨A * Real.cos (ω / 2) - B * Real.sin (ω / 2),
    A * Real.sin (ω / 2) + B * Real.cos (ω / 2), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hgAB t ht, show ω * (t - 1 / 2) = ω * t - ω / 2 by ring, Real.cos_sub, Real.sin_sub]; ring
  · rw [hg'AB t ht, show ω * (t - 1 / 2) = ω * t - ω / 2 by ring, Real.cos_sub, Real.sin_sub]; ring

private lemma exists_pnat_sub_half_mul_pi_of_cos_eq_zero {ω : ℝ} (hω : 0 < ω)
    (hcos : Real.cos ω = 0) : ∃ j : ℕ+, ω = ((j : ℝ) - 1 / 2) * π := by
  obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.mp hcos
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hk_real : 0 < 2 * (k : ℝ) + 1 := by
    by_contra! hle
    have : (2 * (k : ℝ) + 1) * π / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hpi.le) zero_le_two
    linarith
  have hk_nn : 0 ≤ k := by
    by_contra! hlt
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    linarith
  refine ⟨⟨k.toNat + 1, Nat.succ_pos _⟩, ?_⟩
  have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
  change (2 * (k : ℝ) + 1) * π / 2 = ((((k.toNat + 1 : ℕ) : ℝ)) - 1 / 2) * π
  push_cast; rw [hcast]; ring

private lemma exists_pnat_mul_pi_of_sin_eq_zero {ω : ℝ} (hω : 0 < ω)
    (hsin : Real.sin ω = 0) : ∃ j : ℕ+, ω = (j : ℝ) * π := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : 0 < (π : ℝ) := Real.pi_pos
  have hk_pos : 0 < k := by
    by_contra! hle
    have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    have : (k : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 hpi.le
    linarith
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_pos.le
  change ω = ((k.toNat : ℕ) : ℝ) * π; rw [hcast, hk]

/-- **Spectral completeness of standard Wiener eigenfunctions on `(ker T_k)ᗮ`**. -/
theorem hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero_of_ortho
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
    (hu : ∀ j : ℕ+,
      ⟪(wienerEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      (wienerKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 := by
  refine hspan_of_eigenmode_classification posSemidef_wienerKernelMap
    (fun s t ↦ wienerKernelMap_apply (s, t))
    wienerEigenfunMap_apply (fun g ω hg_cont ⟨t₀, ht₀, hgt₀⟩ hω hfeq ↦ ?_) u hu
  have hg_min : ∀ t ∈ Icc (0 : ℝ) 1, g t = ω ^ 2 * minIntegral g t := fun t ht ↦ by
    rw [hfeq t ht]; congr 1; rw [minIntegral_def]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [wienerKernel_symm, wienerKernel_apply]
  let g' : ℝ → ℝ := fun t ↦ ω ^ 2 * ∫ s in t..1, g s
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := fun t ht ↦
    ((hasDerivWithinAt_minIntegral hg_cont ht).const_mul (ω ^ 2)).congr
      (fun x hx ↦ hg_min x hx) (hg_min t ht)
  have hdg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (-ω ^ 2 * g t) (Icc 0 1) t := fun t ht ↦
    ((hasDerivWithinAt_integral_to_one hg_cont ht).const_mul (ω ^ 2)).congr_deriv (by ring)
  obtain ⟨C, D, hgCD, hg'CD⟩ := eq_cos_add_sin_zero_of_hasDerivWithinAt_Icc hω.ne' hdg hdg'
  have hC0 : C = 0 := by
    have h0 := hgCD 0 ⟨le_rfl, zero_le_one⟩
    rw [hg_min 0 ⟨le_rfl, zero_le_one⟩, minIntegral_zero, mul_zero, mul_zero, Real.cos_zero,
      Real.sin_zero] at h0
    linarith
  have hD_ne : D ≠ 0 := fun hD0 ↦ hgt₀ (by rw [hgCD t₀ ht₀, hC0, hD0]; ring)
  have hcos : Real.cos ω = 0 := by
    have h1 := hg'CD 1 ⟨zero_le_one, le_rfl⟩
    have hg'1 : g' 1 = 0 := by simp [g']
    rw [hg'1, hC0, mul_one] at h1
    exact (mul_eq_zero.mp (by linarith : ω * D * Real.cos ω = 0)).resolve_left
      (mul_ne_zero hω.ne' hD_ne)
  obtain ⟨j, rfl⟩ := exists_pnat_sub_half_mul_pi_of_cos_eq_zero hω hcos
  refine ⟨j, D / √2, fun t ht ↦ ?_⟩
  rw [hgCD t ht, hC0, zero_mul, zero_add, wienerEigenfun_apply]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- **Spectral completeness of demeaned Wiener eigenfunctions on `(ker T_{k^μ})ᗮ`**. -/
theorem hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_of_ortho
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
    (hu : ∀ j : ℕ+,
      ⟪(demeanedEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      (demeanedWienerKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 := by
  refine hspan_of_eigenmode_classification posSemidef_demeanedWienerKernelMap
    (fun s t ↦ demeanedWienerKernelMap_apply (s, t))
    demeanedEigenfunMap_apply (fun g ω hg_cont ⟨t₀, ht₀, hgt₀⟩ hω hfeq ↦ ?_) u hu
  have hg0 : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have hK : ContinuousOn (fun p : ℝ × ℝ ↦ demeanedWienerKernel p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      Continuous.continuousOn (by simp only [demeanedWienerKernel_apply]; fun_prop)
    simpa only [one_mul] using integral_weight_eq_zero_of_fredholm hK
      (continuousOn_const (c := (1 : ℝ))) hg_cont
      (fun _ hs ↦ by simpa only [one_mul] using integral_demeanedWienerKernel_eq_zero hs) hfeq
  let M₀ : ℝ := ∫ u in (0 : ℝ)..1, minIntegral g u
  have hg_min : ∀ t ∈ Icc (0 : ℝ) 1, g t = ω ^ 2 * (minIntegral g t - M₀) := fun t ht ↦ by
    rw [hfeq t ht, ← integral_demeanedWienerKernel_mul hg_cont hg0 t]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by rw [demeanedWienerKernel_symm]
  let g' : ℝ → ℝ := fun t ↦ ω ^ 2 * ∫ s in t..1, g s
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := fun t ht ↦
    (((hasDerivWithinAt_minIntegral hg_cont ht).sub_const M₀).const_mul (ω ^ 2)).congr
      (fun x hx ↦ hg_min x hx) (hg_min t ht)
  have hdg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (-ω ^ 2 * g t) (Icc 0 1) t := fun t ht ↦
    ((hasDerivWithinAt_integral_to_one hg_cont ht).const_mul (ω ^ 2)).congr_deriv (by ring)
  obtain ⟨C, D, hgCD, hg'CD⟩ := eq_cos_add_sin_zero_of_hasDerivWithinAt_Icc hω.ne' hdg hdg'
  have hD0 : D = 0 := by
    have h0 := hg'CD 0 ⟨le_rfl, zero_le_one⟩
    have hg'0 : g' 0 = 0 := by simp [g', hg0]
    rw [hg'0, mul_zero, Real.sin_zero, Real.cos_zero] at h0
    exact (mul_eq_zero.mp (by linarith : ω * D = 0)).resolve_left hω.ne'
  have hC_ne : C ≠ 0 := fun hC0 ↦ hgt₀ (by rw [hgCD t₀ ht₀, hC0, hD0]; ring)
  have hsin : Real.sin ω = 0 := by
    have h1 := hg'CD 1 ⟨zero_le_one, le_rfl⟩
    have hg'1 : g' 1 = 0 := by simp [g']
    rw [hg'1, hD0, mul_one] at h1
    exact (mul_eq_zero.mp (by linarith : ω * C * Real.sin ω = 0)).resolve_left
      (mul_ne_zero hω.ne' hC_ne)
  obtain ⟨j, rfl⟩ := exists_pnat_mul_pi_of_sin_eq_zero hω hsin
  refine ⟨j, C / √2, fun t ht ↦ ?_⟩
  rw [hgCD t ht, hD0, zero_mul, add_zero, demeanedEigenfun_apply]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- **Spectral completeness of detrended Wiener eigenfunctions on `(ker T_{k^τ})ᗮ`**. -/
theorem hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_of_ortho
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
    (hu : ∀ j : ℕ+,
      ⟪(detrendedEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      (detrendedWienerKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 := by
  refine hspan_of_eigenmode_classification posSemidef_detrendedWienerKernelMap
    (fun s t ↦ detrendedWienerKernelMap_apply (s, t))
    detrendedEigenfunMap_apply (fun g ω hg_cont ⟨t₀, ht₀, hgt₀⟩ hω hfeq ↦ ?_) u hu
  have hfeq_symm : ∀ t ∈ Icc (0 : ℝ) 1,
      g t = ω ^ 2 * ∫ s in (0 : ℝ)..1, detrendedWienerKernel s t * g s := fun t ht ↦ by
    rw [hfeq t ht]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [detrendedWienerKernel_symm]
  obtain ⟨hg0, hg1⟩ :=
    integral_eq_zero_and_integral_mul_eq_zero_of_fredholm_detrendedWienerKernel hg_cont hfeq_symm
  let M₀ : ℝ := ∫ u in (0 : ℝ)..1, minIntegral g u
  let M₁ : ℝ := ∫ u in (0 : ℝ)..1, u * minIntegral g u
  let α : ℝ := ω ^ 2 * (-4 * M₀ + 6 * M₁)
  let β : ℝ := ω ^ 2 * (6 * M₀ - 12 * M₁)
  have hg_aff : ∀ t ∈ Icc (0 : ℝ) 1, g t = ω ^ 2 * minIntegral g t + α + β * t := fun t ht ↦ by
    rw [hfeq_symm t ht, integral_detrendedWienerKernel_mul hg_cont hg0 hg1 t]
    dsimp [M₀, M₁, α, β]; ring
  let g' : ℝ → ℝ := fun t ↦ ω ^ 2 * (∫ s in t..1, g s) + β
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := fun t ht ↦
    (((((hasDerivWithinAt_minIntegral hg_cont ht).const_mul (ω ^ 2)).add_const α).add
      ((hasDerivAt_id' t).hasDerivWithinAt.const_mul β)).congr_deriv (by dsimp [g']; ring)).congr
      (fun x hx ↦ by dsimp; exact hg_aff x hx) (by dsimp; exact hg_aff t ht)
  have hdg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (-ω ^ 2 * g t) (Icc 0 1) t := fun t ht ↦
    (((hasDerivWithinAt_integral_to_one hg_cont ht).const_mul
      (ω ^ 2)).add_const β).congr_deriv (by ring)
  obtain ⟨A, B, hgAB, _⟩ := eq_cos_add_sin_of_hasDerivWithinAt_Icc hω.ne' hdg hdg'
  let z : ℝ := ω / 2
  have hz_pos : 0 < z := half_pos hω
  let p : ℝ → ℝ := fun t ↦ A * Real.cos (ω * (t - 1 / 2)) + B * Real.sin (ω * (t - 1 / 2))
  have hp_int0 : ∫ t in (0 : ℝ)..1, p t = 2 * A * Real.sin z / ω := by
    let F : ℝ → ℝ := fun t ↦
      (A * Real.sin (ω * (t - 1 / 2)) - B * Real.cos (ω * (t - 1 / 2))) / ω
    have hanti : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (p t) t := fun t _ ↦ by
      have hu := (((hasDerivAt_id' t).sub_const (1 / 2)).const_mul ω).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_sin _).comp t hu).const_mul A |>.sub
        (((Real.hasDerivAt_cos _).comp t hu).const_mul B)).div_const ω).congr_deriv
        (by dsimp [p]; field_simp [hω.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((by fun_prop : Continuous p).intervalIntegrable 0 1)]
    dsimp [F, z]
    rw [show ω * (1 - 1 / 2) = ω / 2 by ring, show ω * (0 - 1 / 2) = -(ω / 2) by ring,
      Real.sin_neg, Real.cos_neg]; ring
  have hp_int1 : ∫ t in (0 : ℝ)..1, (t - 1 / 2) * p t =
      2 * B * (Real.sin z - z * Real.cos z) / ω ^ 2 := by
    let F : ℝ → ℝ := fun t ↦
      (A * (ω * (t - 1 / 2) * Real.sin (ω * (t - 1 / 2)) + Real.cos (ω * (t - 1 / 2))) +
        B * (Real.sin (ω * (t - 1 / 2)) - ω * (t - 1 / 2) * Real.cos (ω * (t - 1 / 2)))) / ω ^ 2
    have hanti : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((t - 1 / 2) * p t) t := fun t _ ↦ by
      have hu := (((hasDerivAt_id' t).sub_const (1 / 2)).const_mul ω).congr_deriv (by ring)
      have hsin := (Real.hasDerivAt_sin _).comp t hu
      have hcos := (Real.hasDerivAt_cos _).comp t hu
      exact ((((hu.mul hsin).add hcos).const_mul A |>.add
        ((hsin.sub (hu.mul hcos)).const_mul B)).div_const (ω ^ 2)).congr_deriv
        (by dsimp [p]; field_simp [hω.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 2) * p t).intervalIntegrable 0 1)]
    dsimp [F, z]
    rw [show ω * (1 - 1 / 2) = ω / 2 by ring, show ω * (0 - 1 / 2) = -(ω / 2) by ring,
      Real.sin_neg, Real.cos_neg]; ring
  have hAsin : A * Real.sin z = 0 := by
    have h0 : ∫ t in (0 : ℝ)..1, p t = ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact (hgAB t ht).symm
    rw [hp_int0, hg0] at h0
    have hnum : 2 * A * Real.sin z = 0 := (div_eq_zero_iff.mp h0).resolve_right hω.ne'
    exact (mul_eq_zero.mp (by linarith : 2 * (A * Real.sin z) = 0)).resolve_left two_ne_zero
  have hBbes : B * (Real.sin z - z * Real.cos z) = 0 := by
    have h0 : ∫ t in (0 : ℝ)..1, (t - 1 / 2) * p t = 0 := by
      have hgp : ∫ t in (0 : ℝ)..1, (t - 1 / 2) * p t =
          ∫ t in (0 : ℝ)..1, (t * g t - (1 / 2) * g t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; rw [hgAB t ht]; ring
      rw [hgp, intervalIntegral.integral_sub
        ((by fun_prop : ContinuousOn (fun t ↦ t * g t) (Icc 0 1)).intervalIntegrable_of_Icc
          zero_le_one)
        ((by fun_prop : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * g t)
          (Icc 0 1)).intervalIntegrable_of_Icc zero_le_one),
        intervalIntegral.integral_const_mul, hg1, hg0]; ring
    rw [hp_int1] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hω.ne')
    exact (mul_eq_zero.mp
      (by linarith : 2 * (B * (Real.sin z - z * Real.cos z)) = 0)).resolve_left two_ne_zero
  by_cases hB : B = 0
  · have hA : A ≠ 0 := fun hA0 ↦ hgt₀ (by rw [hgAB t₀ ht₀, hA0, hB]; ring)
    obtain ⟨n, hn⟩ :=
      exists_pnat_mul_pi_of_sin_eq_zero hz_pos ((mul_eq_zero.mp hAsin).resolve_left hA)
    have hω_eq : ω = 2 * (n : ℝ) * π := by dsimp [z] at hn; linarith
    refine ⟨oddPNat n, A * Real.cos ((n : ℝ) * π) / √2, fun t ht ↦ ?_⟩
    rw [hgAB t ht, hB, zero_mul, add_zero, hω_eq, detrendedEigenfun_oddPNat,
      show 2 * (n : ℝ) * π * (t - 1 / 2) = 2 * (n : ℝ) * π * t - (n : ℝ) * π by ring,
      Real.cos_sub, Real.sin_nat_mul_pi, mul_zero, add_zero]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  · have hbes : Real.sin z = z * Real.cos z :=
      sub_eq_zero.mp ((mul_eq_zero.mp hBbes).resolve_left hB)
    have hA0 : A = 0 :=
      (mul_eq_zero.mp hAsin).resolve_right (sin_ne_zero_of_sin_eq_mul_cos hz_pos.ne' hbes)
    obtain ⟨n, hn⟩ := (sin_eq_mul_cos_iff_exists_besselRoot32 hz_pos).mp hbes
    have hω_eq : ω = 2 * besselRoot32 n := by dsimp [z] at hn; linarith
    let c₀ : ℝ := (-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n))
    have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.sqrt_pos.mpr (detrendedNormFactor_evenPNat_pos n)).ne'
    refine ⟨evenPNat n, B / c₀, fun t ht ↦ ?_⟩
    rw [hgAB t ht, hA0, zero_mul, zero_add, hω_eq, detrendedEigenfun_evenPNat]
    have hc₀_def : (-1 : ℝ) ^ ((n : ℕ) + 1) * √(detrendedNormFactor (evenPNat n)) = c₀ := rfl
    rw [hc₀_def]; field_simp [hc₀_ne]

/-- **Spectral completeness of Brownian bridge eigenfunctions on `(ker T_{bridge})ᗮ`**. -/
theorem hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero_of_ortho
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
    (hu : ∀ j : ℕ+,
      ⟪(bridgeEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) :
    hilbertSchmidtIntegralCLM
      (bridgeKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 := by
  refine hspan_of_eigenmode_classification posSemidef_bridgeKernelMap
    (fun s t ↦ bridgeKernelMap_apply (s, t))
    bridgeEigenfunMap_apply (fun g ω hg_cont ⟨t₀, ht₀, hgt₀⟩ hω hfeq ↦ ?_) u hu
  let I₁ : ℝ := ∫ s in (0 : ℝ)..1, s * g s
  have hg_br : ∀ t ∈ Icc (0 : ℝ) 1, g t = ω ^ 2 * (minIntegral g t - t * I₁) := fun t ht ↦ by
    rw [hfeq t ht]; congr 1
    have hm : IntervalIntegrable (fun s : ℝ ↦ min s t * g s) volume 0 1 :=
      ((continuous_id.min continuous_const).continuousOn.mul hg_cont).intervalIntegrable_of_Icc
        zero_le_one
    have hp : IntervalIntegrable (fun s : ℝ ↦ t * (s * g s)) volume 0 1 :=
      (continuousOn_const.mul (continuousOn_id.mul hg_cont)).intervalIntegrable_of_Icc zero_le_one
    have heq : (fun s : ℝ ↦ bridgeKernel t s * g s) = fun s ↦ min s t * g s - t * (s * g s) := by
      ext s; simp only [bridgeKernel_apply, min_comm t s]; ring
    rw [heq, intervalIntegral.integral_sub hm hp, intervalIntegral.integral_const_mul,
      ← minIntegral_def]
  let g' : ℝ → ℝ := fun t ↦ ω ^ 2 * ((∫ s in t..1, g s) - I₁)
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := fun t ht ↦
    ((((hasDerivWithinAt_minIntegral hg_cont ht).sub
      ((hasDerivAt_id' t).hasDerivWithinAt.mul_const I₁)).const_mul (ω ^ 2)).congr_deriv
      (by dsimp [g']; ring)).congr (fun x hx ↦ by dsimp; exact hg_br x hx)
      (by dsimp; exact hg_br t ht)
  have hdg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (-ω ^ 2 * g t) (Icc 0 1) t := fun t ht ↦
    (((hasDerivWithinAt_integral_to_one hg_cont ht).sub_const I₁).const_mul
      (ω ^ 2)).congr_deriv (by ring)
  obtain ⟨C, D, hgCD, _⟩ := eq_cos_add_sin_zero_of_hasDerivWithinAt_Icc hω.ne' hdg hdg'
  have hC0 : C = 0 := by
    have h0 := hgCD 0 ⟨le_rfl, zero_le_one⟩
    rw [hg_br 0 ⟨le_rfl, zero_le_one⟩, minIntegral_zero, zero_mul, sub_zero, mul_zero, mul_zero,
      Real.cos_zero, Real.sin_zero] at h0
    linarith
  have hD_ne : D ≠ 0 := fun hD0 ↦ hgt₀ (by rw [hgCD t₀ ht₀, hC0, hD0]; ring)
  have hsin : Real.sin ω = 0 := by
    have h1 := hgCD 1 ⟨zero_le_one, le_rfl⟩
    have hm1 : minIntegral g 1 = I₁ := by
      rw [minIntegral_def]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs; rw [min_eq_left hs.2]
    rw [hg_br 1 ⟨zero_le_one, le_rfl⟩, hm1, one_mul, sub_self, mul_zero, hC0, zero_mul, zero_add,
      mul_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hD_ne
  obtain ⟨j, rfl⟩ := exists_pnat_mul_pi_of_sin_eq_zero hω hsin
  refine ⟨j, D / √2, fun t ht ↦ ?_⟩
  rw [hgCD t ht, hC0, zero_mul, zero_add, bridgeEigenfun_apply]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma eq_zero_on_Ioo_of_ae_restrict_Icc {F : ℝ → ℝ} (hF : Continuous F)
    (hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), F t = 0) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    F t = 0 := by
  by_contra hFt
  let U : Set ℝ := Ioo (0 : ℝ) 1 ∩ {x | F x ≠ 0}
  have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun hF continuous_const)
  have hzero : volume U = 0 := by
    have hsub : U ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ Ioo_subset_Icc_self hx.1
    rw [← inter_eq_left.mpr hsub, ← Measure.restrict_apply hU_open.measurableSet]
    exact measure_mono_null (fun _ hx ↦ hx.2) hae
  exact (hU_open.measure_pos volume ⟨t, ht, hFt⟩).ne' hzero

private lemma integrable_mul_of_continuous {φ v : ℝ → ℝ} (hφ : Continuous φ)
    (hv : Integrable v volume) (hsupp : ∀ s ∉ Icc (0 : ℝ) 1, v s = 0) :
    Integrable (fun s ↦ φ s * v s) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  refine (hv.norm.const_mul C).mono'
    (hφ.measurable.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)
  · simp [hsupp s hs]

private lemma inner_toLp_Icc (g₁ g₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) (g₁' g₂' : ℝ → ℝ)
    (hg₁ : ∀ t : Set.Icc (0 : ℝ) 1, g₁ t = g₁' t)
    (hg₂ : ∀ t : Set.Icc (0 : ℝ) 1, g₂ t = g₂' t) :
    ⟪g₁.toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ,
      g₂.toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ⟫_ℝ =
      ∫ s in (0 : ℝ)..1, g₁' s * g₂' s := by
  let μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume
  rw [L2.inner_def]
  have hae : (∫ x : Set.Icc (0 : ℝ) 1, ⟪(g₁.toLp 2 μ ℝ) x, (g₂.toLp 2 μ ℝ) x⟫_ℝ ∂μ) =
      ∫ x : Set.Icc (0 : ℝ) 1, g₁ x * g₂ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [g₁.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      g₂.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hae]
  exact integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one fun t ↦ by rw [hg₁, hg₂]

private lemma hilbertSchmidtIntegralCLM_toLp_eq_zero
    {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hK : ∀ x : Set.Icc (0 : ℝ) 1, ∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * f y ∂μ = 0) :
    hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (f.toLp 2 μ ℝ) = 0 := by
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    Lp.coeFn_zero ℝ 2 μ] with x hKx h0
  rw [h0, Pi.zero_apply]
  have hint : (∫ y : Set.Icc (0 : ℝ) 1,
      (K.toLp 2 (μ.prod μ) ℝ) (x, y) * (f.toLp 2 μ ℝ) y ∂μ) =
      ∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * f y ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hKx, f.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hyK hyf
    rw [hyK, hyf]
  rw [hint, hK x]

private lemma ae_eq_linear_of_hilbertSchmidtIntegralCLM_eq_zero
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} (p₀ p₁ p₂ p₃ : ℝ → ℝ)
    (hp₀ : Continuous p₀) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (hp₃ : Continuous p₃)
    (hK : ∀ x y : Set.Icc (0 : ℝ) 1,
      K (x, y) = min x.1 y.1 + (p₀ y.1 + p₁ y.1 * x.1 + p₂ y.1 * x.1 ^ 2 + p₃ y.1 * x.1 ^ 3))
    {u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)}
    (hu : hilbertSchmidtIntegralCLM
      (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    let v : ℝ → ℝ :=
      (Icc (0 : ℝ) 1).indicator (Function.extend (Subtype.val : Icc (0 : ℝ) 1 → ℝ) u 0)
    ∀ᵐ y ∂Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume,
      u y = 2 * (∫ s in (0 : ℝ)..1, p₂ s * v s) + 6 * (∫ s in (0 : ℝ)..1, p₃ s * v s) * y.1 := by
  let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
  have hemb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) μ = volume.restrict (Icc 0 1) := by
    rw [hemb.map_comap, Subtype.range_coe]
  let v : ℝ → ℝ :=
    (Icc (0 : ℝ) 1).indicator (Function.extend (Subtype.val : Icc (0 : ℝ) 1 → ℝ) u 0)
  have hv_apply (y : Icc (0 : ℝ) 1) : v y.1 = u y := by simp [v, y.2]
  have hv_supp (s : ℝ) (hs : s ∉ Icc (0 : ℝ) 1) : v s = 0 := by simp [v, hs]
  have hv_int : Integrable v volume := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    change Integrable _ (volume.restrict (Icc 0 1))
    rw [← hmap, hemb.integrable_map_iff]
    exact ((Lp.memLp u).integrable one_le_two).congr
      (Eventually.of_forall fun y ↦ (Subtype.val_injective.extend_apply u 0 y).symm)
  have hsv_int : Integrable (fun s : ℝ ↦ s * v s) volume :=
    integrable_mul_of_continuous continuous_id hv_int hv_supp
  let a₀ : ℝ := ∫ s in (0 : ℝ)..1, p₀ s * v s
  let a₁ : ℝ := ∫ s in (0 : ℝ)..1, p₁ s * v s
  let a₂ : ℝ := ∫ s in (0 : ℝ)..1, p₂ s * v s
  let a₃ : ℝ := ∫ s in (0 : ℝ)..1, p₃ s * v s
  let H : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..1, v s) - ∫ s in (0 : ℝ)..t, v s
  let G : ℝ → ℝ :=
    fun t ↦ (∫ s in (0 : ℝ)..t, s * v s) + t * H t + (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3)
  have hG_cont : Continuous G :=
    ((intervalIntegral.continuous_primitive (fun _ _ ↦ hsv_int.intervalIntegrable) 0).add
      (continuous_id.mul (continuous_const.sub
        (intervalIntegral.continuous_primitive (fun _ _ ↦ hv_int.intervalIntegrable) 0)))).add
      (by fun_prop)
  have hmin_int {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      ∫ s in (0 : ℝ)..1, min x s * v s =
        (∫ s in (0 : ℝ)..x, s * v s) + x * H x := by
    have hm : Integrable (fun s ↦ min x s * v s) volume :=
      integrable_mul_of_continuous (continuous_const.min continuous_id) hv_int hv_supp
    have hm1 : IntervalIntegrable (fun s ↦ min x s * v s) volume 0 x := hm.intervalIntegrable
    have hm2 : IntervalIntegrable (fun s ↦ min x s * v s) volume x 1 := hm.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hm1 hm2]
    have h1 : (∫ s in (0 : ℝ)..x, min x s * v s) = ∫ s in (0 : ℝ)..x, s * v s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hx.1] at hs; rw [min_eq_right hs.2]
    have h2 : (∫ s in x..1, min x s * v s) = x * H x := by
      have hc : (∫ s in x..1, min x s * v s) = x * ∫ s in x..1, v s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hx.2] at hs; rw [min_eq_left hs.1]
      rw [hc]; congr 1
      rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
        hv_int.intervalIntegrable hv_int.intervalIntegrable]
    rw [h1, h2]
  have hG_eq (x : Icc (0 : ℝ) 1) : ∫ y : Icc (0 : ℝ) 1, K (x, y) * u y ∂μ = G x.1 := by
    rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g' := fun s ↦ (min x.1 s + (p₀ s + p₁ s * x.1 + p₂ s * x.1 ^ 2 + p₃ s * x.1 ^ 3)) * v s)
      (fun y ↦ by rw [hK x y, hv_apply y])]
    have hm : IntervalIntegrable (fun s ↦ min x.1 s * v s) volume 0 1 :=
      (integrable_mul_of_continuous (continuous_const.min continuous_id)
        hv_int hv_supp).intervalIntegrable
    have i0 : IntervalIntegrable (fun s ↦ p₀ s * v s) volume 0 1 :=
      (integrable_mul_of_continuous hp₀ hv_int hv_supp).intervalIntegrable
    have i1 : IntervalIntegrable (fun s ↦ x.1 * (p₁ s * v s)) volume 0 1 :=
      (integrable_mul_of_continuous hp₁ hv_int hv_supp).intervalIntegrable.const_mul x.1
    have i2 : IntervalIntegrable (fun s ↦ x.1 ^ 2 * (p₂ s * v s)) volume 0 1 :=
      (integrable_mul_of_continuous hp₂ hv_int hv_supp).intervalIntegrable.const_mul (x.1 ^ 2)
    have i3 : IntervalIntegrable (fun s ↦ x.1 ^ 3 * (p₃ s * v s)) volume 0 1 :=
      (integrable_mul_of_continuous hp₃ hv_int hv_supp).intervalIntegrable.const_mul (x.1 ^ 3)
    have hsplit : (fun s ↦
        (min x.1 s + (p₀ s + p₁ s * x.1 + p₂ s * x.1 ^ 2 + p₃ s * x.1 ^ 3)) * v s) =
        fun s ↦ min x.1 s * v s + (((p₀ s * v s + x.1 * (p₁ s * v s)) +
          x.1 ^ 2 * (p₂ s * v s)) + x.1 ^ 3 * (p₃ s * v s)) := by ext s; ring
    rw [hsplit, intervalIntegral.integral_add hm (((i0.add i1).add i2).add i3),
      intervalIntegral.integral_add ((i0.add i1).add i2) i3,
      intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hmin_int x.2]
    dsimp [G, H, a₀, a₁, a₂, a₃]; ring
  have hG_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), G t = 0 := by
    rw [← hmap, hemb.ae_map_iff]
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u,
      Lp.coeFn_zero ℝ 2 μ,
      Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
      with x hTx h0 hKx
    rw [hu, h0, Pi.zero_apply] at hTx
    have hint : ∫ y : Icc (0 : ℝ) 1, (K.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ =
        ∫ y : Icc (0 : ℝ) 1, K (x, y) * u y ∂μ :=
      integral_congr_ae (by filter_upwards [hKx] with y hy; rw [hy])
    rw [← hG_eq x, ← hint, ← hTx]
  have hG_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, G t = 0 := eq_zero_on_Ioo_of_ae_restrict_Icc hG_cont hG_ae
  let G₁ : ℝ → ℝ := fun t ↦ H t + a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2
  have hG₁_cont : Continuous G₁ :=
    (((continuous_const.sub (intervalIntegral.continuous_primitive
      (fun _ _ ↦ hv_int.intervalIntegrable) 0)).add continuous_const).add
      (continuous_const.mul continuous_id)).add (continuous_const.mul (continuous_id.pow 2))
  have h0_u : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
  have hG₁_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), G₁ t = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' isOpen_Ioo.measurableSet]
    filter_upwards [hsv_int.intervalIntegrable.ae_hasDerivAt_integral,
      hv_int.intervalIntegrable.ae_hasDerivAt_integral] with t hd_sv hd_v ht
    have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
    have hdH : HasDerivAt H (-v t) t := by
      simpa only [zero_sub] using (hd_v ht_u 0 h0_u).const_sub (∫ s in (0 : ℝ)..1, v s)
    have hp : HasDerivAt (fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)
        (a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2) t :=
      (((((hasDerivAt_id' t).const_mul a₁).const_add a₀).fun_add
        (((hasDerivAt_id' t).pow 2).const_mul a₂)).fun_add
        (((hasDerivAt_id' t).pow 3).const_mul a₃)).congr_deriv (by ring)
    have hdG : HasDerivAt G (G₁ t) t :=
      (((hd_sv ht_u 0 h0_u).fun_add ((hasDerivAt_id' t).fun_mul hdH)).fun_add hp).congr_deriv
        (by dsimp [G, G₁]; ring)
    exact hdG.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hG_Ioo))
  have hG₁_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, G₁ t = 0 := eq_zero_on_Ioo_of_ae_restrict_Icc hG₁_cont hG₁_ae
  have hv_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), v t = 2 * a₂ + 6 * a₃ * t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' isOpen_Ioo.measurableSet]
    filter_upwards [hv_int.intervalIntegrable.ae_hasDerivAt_integral] with t hd_v ht
    have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
    have hdH : HasDerivAt H (-v t) t := by
      simpa only [zero_sub] using (hd_v ht_u 0 h0_u).const_sub (∫ s in (0 : ℝ)..1, v s)
    have hdG₁ : HasDerivAt G₁ (-v t + 2 * a₂ + 6 * a₃ * t) t :=
      (((hdH.add_const a₁).fun_add ((hasDerivAt_id' t).const_mul (2 * a₂))).fun_add
        (((hasDerivAt_id' t).pow 2).const_mul (3 * a₃))).congr_deriv (by dsimp [G₁]; ring)
    have hz := hdG₁.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hG₁_Ioo))
    linarith
  rw [← hmap, hemb.ae_map_iff] at hv_ae
  filter_upwards [hv_ae] with y hy
  rw [← hv_apply y, hy]

private lemma eq_zero_of_hilbertSchmidtIntegralCLM_min_sub_mul
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} (c : ℝ)
    (hK : ∀ x y : Set.Icc (0 : ℝ) 1, K (x, y) = min x.1 y.1 - c * y.1 * x.1)
    {u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)}
    (hu : hilbertSchmidtIntegralCLM
      (K.toLp 2 ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    u = 0 := by
  let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
  have hae := ae_eq_linear_of_hilbertSchmidtIntegralCLM_eq_zero
    (fun _ ↦ 0) (fun s ↦ -c * s) (fun _ ↦ 0) (fun _ ↦ 0)
    continuous_const (continuous_const.mul continuous_id) continuous_const continuous_const
    (fun x y ↦ by rw [hK x y]; ring) hu
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 μ] with y hy h0
  rw [hy, h0, Pi.zero_apply]; simp

/-- **Injectivity (`ker T_k = {0}`) of the standard Wiener integral operator** on `L²([0, 1])`. -/
theorem eq_zero_of_hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero
    {u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)}
    (hu : hilbertSchmidtIntegralCLM
      (wienerKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    u = 0 :=
  eq_zero_of_hilbertSchmidtIntegralCLM_min_sub_mul 0
    (fun x y ↦ by simp [wienerKernelMap_apply, wienerKernel_apply]) hu

/-- **Injectivity (`ker T_{bridge} = {0}`) of the Brownian bridge integral operator** on
`L²([0, 1])`. -/
theorem eq_zero_of_hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero
    {u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)}
    (hu : hilbertSchmidtIntegralCLM
      (bridgeKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0) :
    u = 0 :=
  eq_zero_of_hilbertSchmidtIntegralCLM_min_sub_mul 1
    (fun x y ↦ by simp only [bridgeKernelMap_apply, bridgeKernel_apply]; ring) hu

/-- **Kernel characterization of the demeaned Wiener integral operator**: `T_{k^μ} u = 0` iff `u`
lies in the 1-dimensional subspace of constant functions on `[0, 1]`. -/
theorem hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_iff
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :
    hilbertSchmidtIntegralCLM
      (demeanedWienerKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 ↔
      u ∈ Submodule.span ℝ
        {((ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ)} := by
  let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
  let e₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 : ℝ)
  constructor
  · intro hu
    have hae := ae_eq_linear_of_hilbertSchmidtIntegralCLM_eq_zero
      (fun s ↦ -s + (1 / 2) * s ^ 2 + 1 / 3) (fun _ ↦ -1) (fun _ ↦ 1 / 2) (fun _ ↦ 0)
      (by fun_prop) continuous_const continuous_const continuous_const
      (fun x y ↦ by simp only [demeanedWienerKernelMap_apply, demeanedWienerKernel_apply]; ring) hu
    set c : ℝ := 2 * ∫ s in (0 : ℝ)..1,
      (1 / 2 : ℝ) * ((Icc (0 : ℝ) 1).indicator (Function.extend Subtype.val u 0) s)
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [← map_smul]; refine Lp.ext ?_
    filter_upwards [hae, (c • e₀).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy hcoe
    rw [hy, hcoe]; simp [e₀, c]
  · intro hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, hilbertSchmidtIntegralCLM_toLp_eq_zero (fun x ↦ ?_), smul_zero]
    rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g' := fun s ↦ demeanedWienerKernel x.1 s) (fun y ↦ by simp)]
    simp_rw [demeanedWienerKernel_symm x.1]
    exact integral_demeanedWienerKernel_eq_zero x.2

/-- **Kernel characterization of the detrended Wiener integral operator**: `T_{k^τ} u = 0` iff `u`
lies in the 2-dimensional subspace of affine linear functions `a + b t` on `[0, 1]`. -/
theorem hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_iff
    (u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :
    hilbertSchmidtIntegralCLM
      (detrendedWienerKernelMap.toLp 2
        ((Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).prod
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) ℝ) u = 0 ↔
      u ∈ Submodule.span ℝ
        {((ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ),
         ((⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ)} := by
  let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
  let e₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 : ℝ)
  let e₁ : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  constructor
  · intro hu
    have hae := ae_eq_linear_of_hilbertSchmidtIntegralCLM_eq_zero
      (fun s ↦ -(11 / 10) * s + 2 * s ^ 2 - s ^ 3 + 2 / 15)
      (fun s ↦ -(11 / 10) - 3 * s ^ 2 + 2 * s ^ 3 + (6 / 5) * s)
      (fun s ↦ 2 - 3 * s) (fun s ↦ -1 + 2 * s)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun x y ↦ by
        simp only [detrendedWienerKernelMap_apply, detrendedWienerKernel_apply]; ring) hu
    let v : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (Function.extend Subtype.val u 0)
    set a : ℝ := 2 * ∫ s in (0 : ℝ)..1, (2 - 3 * s) * v s
    set b : ℝ := 6 * ∫ s in (0 : ℝ)..1, (-1 + 2 * s) * v s
    refine Submodule.mem_span_pair.mpr ⟨a, b, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add]; refine Lp.ext ?_
    filter_upwards [hae, (a • e₀ + b • e₁).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy hcoe
    rw [hy, hcoe]; simp [e₀, e₁, a, b, v]
  · intro hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
    rw [map_add, map_smul, map_smul]
    have hT0 : hilbertSchmidtIntegralCLM (detrendedWienerKernelMap.toLp 2 (μ.prod μ) ℝ)
        (e₀.toLp 2 μ ℝ) = 0 := hilbertSchmidtIntegralCLM_toLp_eq_zero fun x ↦ by
      rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
        (g' := fun s ↦ detrendedWienerKernel x.1 s) (fun y ↦ by simp [e₀])]
      simp_rw [detrendedWienerKernel_symm x.1]; exact integral_detrendedWienerKernel_eq_zero x.2
    have hT1 : hilbertSchmidtIntegralCLM (detrendedWienerKernelMap.toLp 2 (μ.prod μ) ℝ)
        (e₁.toLp 2 μ ℝ) = 0 := hilbertSchmidtIntegralCLM_toLp_eq_zero fun x ↦ by
      rw [integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
        (g' := fun s ↦ s * detrendedWienerKernel x.1 s) (fun y ↦ by simp [e₁, mul_comm])]
      simp_rw [detrendedWienerKernel_symm x.1]; exact integral_mul_detrendedWienerKernel_eq_zero x.2
    rw [hT0, hT1, smul_zero, smul_zero, add_zero]

private lemma orthogonal_range_eq_of_ker_iff {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)} {f : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    {S : Submodule ℝ (Lp ℝ 2 μ)}
    (hspan : ∀ u : Lp ℝ 2 μ, (∀ j : ℕ+, ⟪(f j).toLp 2 μ ℝ, u⟫_ℝ = 0) →
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0)
    (hker : ∀ u : Lp ℝ 2 μ, hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0 ↔ u ∈ S)
    (horth : ∀ u ∈ S, ∀ j : ℕ+, ⟪(f j).toLp 2 μ ℝ, u⟫_ℝ = 0) :
    (Submodule.span ℝ (Set.range fun j : ℕ+ ↦ (f j).toLp 2 μ ℝ))ᗮ = S := by
  refine le_antisymm (fun u hu ↦ (hker u).mp (hspan u fun j ↦ ?_))
    (fun u hu ↦ (Submodule.mem_orthogonal _ u).mpr fun v hv ↦ ?_)
  · rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨j, rfl⟩)
  · induction hv using Submodule.span_induction with
    | mem _ h => rcases h with ⟨j, rfl⟩; exact horth u hu j
    | zero => exact inner_zero_left _
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **Exact orthogonal complement of the demeaned Wiener eigenfunctions**: the closed span of
`{demeanedEigenfunMap j : j ≥ 1}` is the orthogonal complement of the constant functions on
`[0, 1]`. -/
theorem orthogonal_range_demeanedEigenfunMap :
    (Submodule.span ℝ (Set.range fun j : ℕ+ ↦
      (demeanedEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))ᗮ =
      Submodule.span ℝ
        {((ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ)} := by
  refine orthogonal_range_eq_of_ker_iff
    hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_of_ortho
    hilbertSchmidtIntegralCLM_demeanedWienerKernelMap_eq_zero_iff fun u hu j ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [inner_smul_right, inner_toLp_Icc (demeanedEigenfunMap j) _ (demeanedEigenfun j)
    (fun _ ↦ 1) (demeanedEigenfunMap_apply j) (fun _ ↦ rfl)]
  simp only [mul_one, integral_demeanedEigenfun j, mul_zero]

/-- **Exact orthogonal complement of the detrended Wiener eigenfunctions**: the closed span of
`{detrendedEigenfunMap j : j ≥ 1}` is the orthogonal complement of the affine linear trends
`span {1, t}` on `[0, 1]`. -/
theorem orthogonal_range_detrendedEigenfunMap :
    (Submodule.span ℝ (Set.range fun j : ℕ+ ↦
      (detrendedEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))ᗮ =
      Submodule.span ℝ
        {((ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ),
         ((⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)).toLp 2
          (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ)} := by
  refine orthogonal_range_eq_of_ker_iff
    hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_of_ortho
    hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_iff fun u hu j ↦ ?_
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_toLp_Icc (detrendedEigenfunMap j) _ (detrendedEigenfun j) (fun _ ↦ 1)
      (detrendedEigenfunMap_apply j) (fun _ ↦ rfl),
    inner_toLp_Icc (detrendedEigenfunMap j) _ (detrendedEigenfun j) (fun s ↦ s)
      (detrendedEigenfunMap_apply j) (fun _ ↦ rfl)]
  simp_rw [mul_one, mul_comm (detrendedEigenfun j _) _]
  rw [integral_detrendedEigenfun j, integral_mul_detrendedEigenfun j, mul_zero, mul_zero, add_zero]

private lemma span_orthogonal_eq_bot_of_ker {f : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hker : ∀ u : Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      (∀ j : ℕ+, ⟪(f j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ, u⟫_ℝ = 0) → u = 0) :
    (Submodule.span ℝ (Set.range fun j : ℕ+ ↦
      (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  refine hker u fun j ↦ ?_
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Orthonormal Hilbert basis of `L²([0, 1])` formed by standard Wiener eigenfunctions**
(`Basel13.tex`, lines 135–137). -/
def wienerHilbertBasis :
    HilbertBasis ℕ+ ℝ (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_wienerEigenfunMap
    (span_orthogonal_eq_bot_of_ker fun u hu ↦
      eq_zero_of_hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero
        (hilbertSchmidtIntegralCLM_wienerKernelMap_eq_zero_of_ortho u hu))

@[simp, grind =]
theorem coe_wienerHilbertBasis :
    ⇑wienerHilbertBasis = fun j : ℕ+ ↦
      (wienerEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **Orthonormal Hilbert basis of `L²([0, 1])` formed by Brownian bridge eigenfunctions**
(`Basel13.tex`, lines 199–200). -/
def bridgeHilbertBasis :
    HilbertBasis ℕ+ ℝ (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_bridgeEigenfunMap
    (span_orthogonal_eq_bot_of_ker fun u hu ↦
      eq_zero_of_hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero
        (hilbertSchmidtIntegralCLM_bridgeKernelMap_eq_zero_of_ortho u hu))

@[simp, grind =]
theorem coe_bridgeHilbertBasis :
    ⇑bridgeHilbertBasis = fun j : ℕ+ ↦
      (bridgeEigenfunMap j).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

private lemma mem_orthogonal_range_of_shift {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {f : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ)} {g : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)} (d : ℕ)
    (hshift : ∀ k : ℕ, g (k + d) = f (Nat.succPNat k)) {u : Lp ℝ 2 μ}
    (hu : u ∈ (Submodule.span ℝ (Set.range fun n : ℕ ↦ (g n).toLp 2 μ ℝ))ᗮ) :
    u ∈ (Submodule.span ℝ (Set.range fun j : ℕ+ ↦ (f j).toLp 2 μ ℝ))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨j, rfl⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    have hj : f j = g (m + d) := by rw [hshift m]; congr 1; exact PNat.eq hm
    dsimp only; rw [hj]
    exact (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨m + d, rfl⟩)
  | zero => exact inner_zero_right _
  | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]

private lemma orthonormal_prepend_one {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {f g : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)} (hgS : ∀ k : ℕ, g (k + 1) = f k)
    (horth : Orthonormal ℝ (fun k : ℕ ↦ (f k).toLp 2 μ ℝ))
    (hnorm0 : ⟪(g 0).toLp 2 μ ℝ, (g 0).toLp 2 μ ℝ⟫_ℝ = 1)
    (hzero : ∀ k : ℕ, ⟪(g 0).toLp 2 μ ℝ, (f k).toLp 2 μ ℝ⟫_ℝ = 0) :
    Orthonormal ℝ (fun n : ℕ ↦ (g n).toLp 2 μ ℝ) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  split_ifs with h
  · subst h; rcases m with _ | k
    · exact hnorm0
    · rw [hgS k]; exact (orthonormal_iff_ite.mp horth k k).trans (ite_eq_left_iff.mpr (by tauto))
  · rcases m with _ | m <;> rcases n with _ | n
    · exact absurd rfl h
    · rw [hgS n]; exact hzero n
    · rw [hgS m, real_inner_comm]; exact hzero m
    · rw [hgS m, hgS n]; exact horth.inner_eq_zero (fun heq ↦ h (congr_arg Nat.succ heq))

private lemma orthonormal_succPNat {f : ℕ+ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (horth : Orthonormal ℝ (fun j : ℕ+ ↦
      (f j).toLp 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ)) :
    Orthonormal ℝ (fun k : ℕ ↦ (f (Nat.succPNat k)).toLp 2
      (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  split_ifs with h
  · subst h; exact (orthonormal_iff_ite.mp horth _ _).trans (ite_eq_left_iff.mpr (by tauto))
  · exact horth.inner_eq_zero fun heq ↦ h (Nat.succ_injective (congr_arg Subtype.val heq))

/-- Fourier cosine basis functions on `[0, 1]`, prepending `1` at `n = 0` to
`demeanedEigenfunMap` (`j ≥ 1`). -/
def demeanedCosineBasisMap (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  Nat.casesOn n (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)) fun k ↦
    demeanedEigenfunMap (Nat.succPNat k)

/-- Definitional unfolding of `demeanedCosineBasisMap`. -/
theorem demeanedCosineBasisMap_def (n : ℕ) :
    demeanedCosineBasisMap n =
      Nat.casesOn n (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)) fun k ↦
        demeanedEigenfunMap (Nat.succPNat k) := by rfl

@[simp, grind =]
theorem demeanedCosineBasisMap_zero :
    demeanedCosineBasisMap 0 = ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ) := by rfl

@[simp, grind =]
theorem demeanedCosineBasisMap_succ (k : ℕ) :
    demeanedCosineBasisMap (k + 1) = demeanedEigenfunMap (Nat.succPNat k) := by rfl

/-- **Orthonormal Fourier cosine Hilbert basis of `L²([0, 1])`** completing `demeanedEigenfunMap`
with the constant zero-frequency mode `1`. -/
def demeanedCosineHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_prepend_one demeanedCosineBasisMap_succ
      (orthonormal_succPNat orthonormal_demeanedEigenfunMap)
      (by rw [demeanedCosineBasisMap_zero,
        inner_toLp_Icc _ _ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)]; simp)
      fun k ↦ by
        rw [demeanedCosineBasisMap_zero, inner_toLp_Icc _ _ (fun _ ↦ 1)
          (demeanedEigenfun (Nat.succPNat k)) (fun _ ↦ rfl) (demeanedEigenfunMap_apply _)]
        simpa only [one_mul] using integral_demeanedEigenfun (Nat.succPNat k))
    (by
      let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
      let e₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 : ℝ)
      rw [Submodule.eq_bot_iff]; intro u hu
      have hu_span : u ∈ Submodule.span ℝ {e₀.toLp 2 μ ℝ} := by
        rw [← orthogonal_range_demeanedEigenfunMap]
        exact mem_orthogonal_range_of_shift 1 demeanedCosineBasisMap_succ hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_span
      have h0 : ⟪e₀.toLp 2 μ ℝ, c • e₀.toLp 2 μ ℝ⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨0, rfl⟩)
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_smul_left, h0, mul_zero])

@[simp, grind =]
theorem coe_demeanedCosineHilbertBasis :
    ⇑demeanedCosineHilbertBasis = fun n : ℕ ↦
      (demeanedCosineBasisMap n).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Orthonormal basis functions on `[0, 1]` completing `detrendedEigenfunMap` (`j ≥ 1`) with the
orthonormal linear-trend Legendre modes `1` (`n = 0`) and `√3 (2t - 1)` (`n = 1`). -/
def detrendedLegendreBasisMap (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  match n with
  | 0 => ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)
  | 1 => ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ √3 * (2 * (t : ℝ) - 1), by fun_prop⟩
  | k + 2 => detrendedEigenfunMap (Nat.succPNat k)

/-- Definitional unfolding of `detrendedLegendreBasisMap`. -/
theorem detrendedLegendreBasisMap_def (n : ℕ) :
    detrendedLegendreBasisMap n =
      match n with
      | 0 => ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)
      | 1 => ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ √3 * (2 * (t : ℝ) - 1), by fun_prop⟩
      | k + 2 => detrendedEigenfunMap (Nat.succPNat k) := by rfl

@[simp, grind =]
theorem detrendedLegendreBasisMap_zero :
    detrendedLegendreBasisMap 0 = ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ) := by rfl

@[simp, grind =]
theorem detrendedLegendreBasisMap_one_apply (t : Set.Icc (0 : ℝ) 1) :
    detrendedLegendreBasisMap 1 t = √3 * (2 * (t : ℝ) - 1) := by rfl

@[simp, grind =]
theorem detrendedLegendreBasisMap_add_two (k : ℕ) :
    detrendedLegendreBasisMap (k + 2) = detrendedEigenfunMap (Nat.succPNat k) := by rfl

/-- **Orthonormal Hilbert basis of `L²([0, 1])`** completing `detrendedEigenfunMap` with the
orthonormal linear-trend Legendre modes `1` and `√3 (2t - 1)`. -/
def detrendedLegendreHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (by
      let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
      have htail : Orthonormal ℝ (fun n : ℕ ↦ (detrendedLegendreBasisMap (n + 1)).toLp 2 μ ℝ) := by
        refine orthonormal_prepend_one detrendedLegendreBasisMap_add_two
          (orthonormal_succPNat orthonormal_detrendedEigenfunMap) ?_ fun k ↦ ?_
        · rw [inner_toLp_Icc _ _ (fun s ↦ √3 * (2 * s - 1)) (fun s ↦ √3 * (2 * s - 1))
            detrendedLegendreBasisMap_one_apply detrendedLegendreBasisMap_one_apply]
          have hanti : ∀ s ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun x : ℝ ↦ (2 * x - 1) ^ 3 / 2)
                ((√3 * (2 * s - 1)) * (√3 * (2 * s - 1))) s := fun s _ ↦ by
            have h := ((((hasDerivAt_id' s).const_mul 2).sub_const 1).pow 3).div_const 2
            refine h.congr_deriv ?_
            have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
            calc (3 * (2 * s - 1) ^ 2 * (2 * 1)) / 2 = (√3 * √3) * (2 * s - 1) ^ 2 := by
                  rw [h3]; ring
              _ = (√3 * (2 * s - 1)) * (√3 * (2 * s - 1)) := by ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
            ((by fun_prop : Continuous fun s : ℝ ↦
              (√3 * (2 * s - 1)) * (√3 * (2 * s - 1))).intervalIntegrable 0 1)]
          norm_num
        · let j := Nat.succPNat k
          have h1 : IntervalIntegrable
              (fun s : ℝ ↦ (2 * √3) * (s * detrendedEigenfun j s)) volume 0 1 :=
            (continuous_const.mul (continuous_id.mul
              (continuous_detrendedEigenfun j))).intervalIntegrable 0 1
          have h2 : IntervalIntegrable (fun s : ℝ ↦ √3 * detrendedEigenfun j s) volume 0 1 :=
            (continuous_const.mul (continuous_detrendedEigenfun j)).intervalIntegrable 0 1
          have heq : (fun s : ℝ ↦ (√3 * (2 * s - 1)) * detrendedEigenfun j s) =
              fun s ↦ (2 * √3) * (s * detrendedEigenfun j s) - √3 * detrendedEigenfun j s := by
            ext s; ring
          rw [inner_toLp_Icc _ _ (fun s ↦ √3 * (2 * s - 1)) (detrendedEigenfun j)
            detrendedLegendreBasisMap_one_apply (detrendedEigenfunMap_apply j),
            heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_mul_detrendedEigenfun j,
            integral_detrendedEigenfun j, mul_zero, mul_zero, sub_zero]
      refine orthonormal_prepend_one (fun _ ↦ rfl) htail
        (by rw [detrendedLegendreBasisMap_zero,
          inner_toLp_Icc _ _ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)]; simp)
        fun k ↦ ?_
      rcases k with _ | m
      · rw [detrendedLegendreBasisMap_zero, inner_toLp_Icc _ _ (fun _ ↦ 1)
          (fun s ↦ √3 * (2 * s - 1)) (fun _ ↦ rfl) detrendedLegendreBasisMap_one_apply]
        have hanti : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ ↦ √3 * (x ^ 2 - x)) (1 * (√3 * (2 * s - 1))) s := fun s _ ↦
          ((((hasDerivAt_id' s).pow 2).sub (hasDerivAt_id' s)).const_mul √3).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
          ((by fun_prop : Continuous fun s : ℝ ↦ 1 * (√3 * (2 * s - 1))).intervalIntegrable 0 1)]
        ring
      · rw [detrendedLegendreBasisMap_add_two, detrendedLegendreBasisMap_zero,
          inner_toLp_Icc _ _ (fun _ ↦ 1) (detrendedEigenfun (Nat.succPNat m)) (fun _ ↦ rfl)
            (detrendedEigenfunMap_apply _)]
        simpa only [one_mul] using integral_detrendedEigenfun (Nat.succPNat m))
    (by
      let μ := Measure.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ) volume
      let e₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 : ℝ)
      let e₁ : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
      rw [Submodule.eq_bot_iff]; intro u hu
      have hu_span : u ∈ Submodule.span ℝ {e₀.toLp 2 μ ℝ, e₁.toLp 2 μ ℝ} := by
        rw [← orthogonal_range_detrendedEigenfunMap]
        exact mem_orthogonal_range_of_shift 2 detrendedLegendreBasisMap_add_two hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu_span
      have h0 : ⟪e₀.toLp 2 μ ℝ, a • e₀.toLp 2 μ ℝ + b • e₁.toLp 2 μ ℝ⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨0, rfl⟩)
      have h1 : ⟪(detrendedLegendreBasisMap 1).toLp 2 μ ℝ,
          a • e₀.toLp 2 μ ℝ + b • e₁.toLp 2 μ ℝ⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨1, rfl⟩)
      have hleg : detrendedLegendreBasisMap 1 = (2 * √3) • e₁ - √3 • e₀ := by
        ext t; simp [e₀, e₁]; ring
      rw [hleg, map_sub, map_smul, map_smul, inner_sub_left, inner_smul_left, inner_smul_left,
        h0, mul_zero, sub_zero] at h1
      have hne : (2 * √3 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
      have he1_zero : ⟪e₁.toLp 2 μ ℝ, a • e₀.toLp 2 μ ℝ + b • e₁.toLp 2 μ ℝ⟫_ℝ = 0 :=
        (mul_eq_zero.mp h1).resolve_left hne
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_add_left, inner_smul_left, inner_smul_left,
        h0, he1_zero, mul_zero, mul_zero, add_zero])

@[simp, grind =]
theorem coe_detrendedLegendreHilbertBasis :
    ⇑detrendedLegendreHilbertBasis = fun n : ℕ ↦
      (detrendedLegendreBasisMap n).toLp 2
        (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end SpectralCompleteness

end Papers.arxiv_2103_13249
