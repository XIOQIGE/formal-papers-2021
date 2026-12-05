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

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2103_13249.KarhunenLoeveExpansion
public import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic

/-!
# Standard, Demeaned, Detrended, and Brownian Bridge Processes and Covariance Kernels

Formalization of the standard Wiener process `W`, demeaned Wiener process `W^μ`, detrended Wiener
process `W^τ`, and Brownian bridge (backed by the canonical `ProbabilityTheory.brownianBridge`
carrier at horizon `T = 1`) on `[0, 1]`, their pathwise orthogonal-projection identities, Gaussian
process laws, quadratic-mean and almost-sure sample-path continuity, and explicit covariance kernels
(`Basel13.tex`, Section 4, lines 145–159, and Section 5, lines 199–200) from Uwe Hassler and Mehdi
Hosseinkouchack, *New Proofs of the Basel Problem using Stochastic Processes*
(`arXiv:2103.13249v1`), building on `Papers.arxiv_2103_13249.KarhunenLoeveExpansion`.

## Main declarations

* `Papers.arxiv_2103_13249.wienerKernel`, `Papers.arxiv_2103_13249.wienerKernelMap`,
  `Papers.arxiv_2103_13249.demeanedWienerKernel`,
  `Papers.arxiv_2103_13249.demeanedWienerKernelMap`,
  `Papers.arxiv_2103_13249.detrendedWienerKernel`,
  `Papers.arxiv_2103_13249.detrendedWienerKernelMap`,
  `Papers.arxiv_2103_13249.bridgeKernel`, `Papers.arxiv_2103_13249.bridgeKernelMap`: explicit
  covariance kernels `k`, `k^μ`, `k^τ`, and the Brownian bridge kernel, with symmetry, diagonal
  evaluations (`k(t, t) = t`, `k^μ(1, 1) = 1 / 3`, `k^τ(1 / 2, 1 / 2) = 1 / 12`,
  `bridgeKernel (1 / 2) (1 / 2) = 1 / 4`), and integral-orthogonality identities
  `Papers.arxiv_2103_13249.integral_demeanedWienerKernel_eq_zero`,
  `Papers.arxiv_2103_13249.integral_detrendedWienerKernel_eq_zero`, and
  `Papers.arxiv_2103_13249.integral_mul_detrendedWienerKernel_eq_zero`.
* `Papers.arxiv_2103_13249.unitWiener`, `Papers.arxiv_2103_13249.demeanedWiener`,
  `Papers.arxiv_2103_13249.unitDemeanedWiener`, `Papers.arxiv_2103_13249.detrendedWiener`,
  `Papers.arxiv_2103_13249.unitDetrendedWiener`, `Papers.arxiv_2103_13249.unitBrownianBridge`
  (defined via `ProbabilityTheory.brownianBridge 1`): processes on `[0, 1]` driven by
  `W : ℝ≥0 → Ω → ℝ`, with pathwise projection identities
  `Papers.arxiv_2103_13249.integral_demeanedWiener_eq_zero`,
  `Papers.arxiv_2103_13249.integral_detrendedWiener_eq_zero`, and
  `Papers.arxiv_2103_13249.integral_mul_detrendedWiener_eq_zero`.
* Gaussian process laws, zero-mean properties, quadratic-mean continuity, almost-sure sample-path
  continuity (`IsBrownianReal.ae_continuous_unitWiener`,
  `IsBrownianReal.ae_continuous_unitDemeanedWiener`,
  `IsBrownianReal.ae_continuous_unitDetrendedWiener`,
  `IsBrownianReal.ae_continuous_unitBrownianBridge`), and exact covariance kernel identifications
  under `IsPreBrownianReal W P` / `IsBrownianReal W P`:
  `Papers.arxiv_2103_13249.IsPreBrownianReal.processCovKernel_unitWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitDetrendedWiener`,
  `Papers.arxiv_2103_13249.IsPreBrownianReal.processCovKernel_unitBrownianBridge`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitBrownianBridge`.
* Unconditional positive semidefiniteness and concrete Wiener-space witness via
  `stdWienerInfinitePi` and `gluedWienerProcess`:
  `Papers.arxiv_2103_13249.posSemidef_wienerKernelMap`,
  `Papers.arxiv_2103_13249.posSemidef_demeanedWienerKernelMap`,
  `Papers.arxiv_2103_13249.posSemidef_detrendedWienerKernelMap`,
  `Papers.arxiv_2103_13249.posSemidef_bridgeKernelMap`,
  `Papers.arxiv_2103_13249.exists_wiener_karhunenLoeve_processes_witness`.

## Source correspondence

* Section 4 (`Basel13.tex`, lines 119–143): re-exported via `public import
  Papers.arxiv_2103_13249.KarhunenLoeveExpansion`.
* Section 4 (`Basel13.tex`, lines 145–159) and Section 5 (`Basel13.tex`, lines 199–200):
  `Papers.arxiv_2103_13249.wienerKernel`, `Papers.arxiv_2103_13249.demeanedWienerKernel`,
  `Papers.arxiv_2103_13249.detrendedWienerKernel`, `Papers.arxiv_2103_13249.bridgeKernel`,
  `Papers.arxiv_2103_13249.unitWiener`, `Papers.arxiv_2103_13249.demeanedWiener`,
  `Papers.arxiv_2103_13249.unitDemeanedWiener`, `Papers.arxiv_2103_13249.detrendedWiener`,
  `Papers.arxiv_2103_13249.unitDetrendedWiener`, `Papers.arxiv_2103_13249.unitBrownianBridge`,
  `Papers.arxiv_2103_13249.integral_demeanedWiener_eq_zero`,
  `Papers.arxiv_2103_13249.integral_detrendedWiener_eq_zero`,
  `Papers.arxiv_2103_13249.integral_mul_detrendedWiener_eq_zero`,
  `Papers.arxiv_2103_13249.IsBrownianReal.ae_continuous_unitWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.ae_continuous_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.ae_continuous_unitDetrendedWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.ae_continuous_unitBrownianBridge`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitDetrendedWiener`,
  `Papers.arxiv_2103_13249.IsBrownianReal.processCovKernel_unitBrownianBridge`,
  `Papers.arxiv_2103_13249.posSemidef_wienerKernelMap`,
  `Papers.arxiv_2103_13249.posSemidef_demeanedWienerKernelMap`,
  `Papers.arxiv_2103_13249.posSemidef_detrendedWienerKernelMap`,
  `Papers.arxiv_2103_13249.posSemidef_bridgeKernelMap`,
  `Papers.arxiv_2103_13249.exists_wiener_karhunenLoeve_processes_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13249

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology InnerProductSpace Complex Matrix

/-! ### Explicit covariance kernels and integral-orthogonality identities -/

section KernelIntegralHelpers

private lemma integral_min_unit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, min s t = t - t ^ 2 / 2 := by
  have hcont : Continuous (fun s : ℝ ↦ min s t) := continuous_id.min continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
  have h1 : (∫ s in (0 : ℝ)..t, min s t) = ∫ s in (0 : ℝ)..t, s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; exact min_eq_left hs.2
  have h2 : (∫ s in t..1, min s t) = ∫ _ in t..1, t :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.2] at hs; exact min_eq_right hs.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_mul_min_unit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, s * min s t = t / 2 - t ^ 3 / 6 := by
  have hcont : Continuous (fun s : ℝ ↦ s * min s t) :=
    continuous_id.mul (continuous_id.min continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
  have h1 : (∫ s in (0 : ℝ)..t, s * min s t) = ∫ s in (0 : ℝ)..t, s ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; rw [min_eq_left hs.2, sq]
  have h2 : (∫ s in t..1, s * min s t) = ∫ s in t..1, t * s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.2] at hs; rw [min_eq_right hs.1, mul_comm]
  rw [h1, h2, integral_pow, intervalIntegral.integral_const_mul, integral_id]; ring

private lemma integral_cubic_poly (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ s in (0 : ℝ)..1, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ c₁ * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ c₂ * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ c₃ * s ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1 |>.add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow]; ring

private lemma integral_quartic_poly (c₁ c₂ c₃ c₄ : ℝ) :
    ∫ s in (0 : ℝ)..1, (c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) =
      c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ c₁ * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ c₂ * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s : ℝ ↦ c₃ * s ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun s : ℝ ↦ c₄ * s ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2 |>.add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow]; ring

end KernelIntegralHelpers

section CovarianceKernels

/-- Standard Wiener covariance kernel `k(s, t) = min s t` on `ℝ × ℝ`. -/
def wienerKernel (s t : ℝ) : ℝ := min s t

/-- Definitional unfolding of `wienerKernel`. -/
theorem wienerKernel_def (s t : ℝ) : wienerKernel s t = min s t := by rfl

@[simp, grind =]
theorem wienerKernel_apply (s t : ℝ) : wienerKernel s t = min s t := by rfl

/-- Symmetry of `wienerKernel`. -/
theorem wienerKernel_symm (s t : ℝ) : wienerKernel s t = wienerKernel t s := min_comm s t

/-- Diagonal identity `wienerKernel t t = t`. -/
@[grind =]
theorem wienerKernel_self (t : ℝ) : wienerKernel t t = t := min_self t

private lemma continuous_wienerKernel_pair :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ wienerKernel p.1 p.2) :=
  (continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd)

/-- Bundled continuous standard Wiener kernel on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
def wienerKernelMap : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ wienerKernel p.1 p.2, continuous_wienerKernel_pair⟩

/-- Definitional unfolding of `wienerKernelMap`. -/
theorem wienerKernelMap_def :
    ⇑wienerKernelMap = fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ wienerKernel p.1 p.2 := by
  rfl

@[simp, grind =]
theorem wienerKernelMap_apply (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    wienerKernelMap p = wienerKernel p.1 p.2 := by rfl

/-- Demeaned Wiener covariance kernel `k^μ(s, t) = min(s, t) - (s + t) + (1 / 2)(s² + t²) + 1 / 3`.
-/
def demeanedWienerKernel (s t : ℝ) : ℝ :=
  min s t - (s + t) + (1 / 2) * (s ^ 2 + t ^ 2) + 1 / 3

/-- Definitional unfolding of `demeanedWienerKernel`. -/
theorem demeanedWienerKernel_def (s t : ℝ) :
    demeanedWienerKernel s t = min s t - (s + t) + (1 / 2) * (s ^ 2 + t ^ 2) + 1 / 3 := by rfl

@[simp, grind =]
theorem demeanedWienerKernel_apply (s t : ℝ) :
    demeanedWienerKernel s t = min s t - (s + t) + (1 / 2) * (s ^ 2 + t ^ 2) + 1 / 3 := by rfl

/-- Symmetry of `demeanedWienerKernel`. -/
theorem demeanedWienerKernel_symm (s t : ℝ) :
    demeanedWienerKernel s t = demeanedWienerKernel t s := by
  simp only [demeanedWienerKernel_apply, min_comm s t]; ring

/-- Diagonal evaluation `k^μ(1, 1) = 1 / 3` used in Proof 2 of `arXiv:2103.13249v1`. -/
@[grind =]
theorem demeanedWienerKernel_one_one : demeanedWienerKernel 1 1 = 1 / 3 := by
  norm_num [demeanedWienerKernel]

/-- Integral orthogonality of `demeanedWienerKernel` to constant functions on `[0, 1]`:
`∫₀¹ k^μ(s, t) ds = 0` for all `t ∈ [0, 1]`. -/
theorem integral_demeanedWienerKernel_eq_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, demeanedWienerKernel s t = 0 := by
  let c₀ : ℝ := -t + (1 / 2) * t ^ 2 + 1 / 3
  have hm : IntervalIntegrable (fun s : ℝ ↦ min s t) volume 0 1 :=
    (continuous_id.min continuous_const).intervalIntegrable 0 1
  have hp : IntervalIntegrable
      (fun s : ℝ ↦ c₀ + (-1 : ℝ) * s + (1 / 2 : ℝ) * s ^ 2 + (0 : ℝ) * s ^ 3) volume 0 1 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 3))).intervalIntegrable 0 1
  have heq : (fun s : ℝ ↦ demeanedWienerKernel s t) =
      fun s ↦ min s t + (c₀ + (-1) * s + (1 / 2) * s ^ 2 + 0 * s ^ 3) := by
    funext s; simp only [demeanedWienerKernel_apply, c₀]; ring
  rw [heq, intervalIntegral.integral_add hm hp, integral_min_unit ht, integral_cubic_poly]
  dsimp [c₀]; ring

private lemma continuous_demeanedWienerKernel_pair :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ demeanedWienerKernel p.1 p.2) := by
  have hfs : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hft : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (((hfs.min hft).sub (hfs.add hft)).add
    (continuous_const.mul ((hfs.pow 2).add (hft.pow 2)))).add continuous_const

/-- Bundled continuous demeaned Wiener kernel on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
def demeanedWienerKernelMap : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ demeanedWienerKernel p.1 p.2, continuous_demeanedWienerKernel_pair⟩

/-- Definitional unfolding of `demeanedWienerKernelMap`. -/
theorem demeanedWienerKernelMap_def :
    ⇑demeanedWienerKernelMap =
      fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ demeanedWienerKernel p.1 p.2 := by rfl

@[simp, grind =]
theorem demeanedWienerKernelMap_apply (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    demeanedWienerKernelMap p = demeanedWienerKernel p.1 p.2 := by rfl

/-- Detrended Wiener covariance kernel
`k^τ(s, t) = min(s, t) - (11 / 10)(s + t) + 2(s² + t²) - (s³ + t³) - 3(st² + ts²) +
2(st³ + ts³) + (6 / 5)st + 2 / 15`. -/
def detrendedWienerKernel (s t : ℝ) : ℝ :=
  min s t - (11 / 10) * (s + t) + 2 * (s ^ 2 + t ^ 2) - (s ^ 3 + t ^ 3) -
    3 * (s * t ^ 2 + t * s ^ 2) + 2 * (s * t ^ 3 + t * s ^ 3) + (6 / 5) * s * t + 2 / 15

/-- Definitional unfolding of `detrendedWienerKernel`. -/
theorem detrendedWienerKernel_def (s t : ℝ) :
    detrendedWienerKernel s t =
      min s t - (11 / 10) * (s + t) + 2 * (s ^ 2 + t ^ 2) - (s ^ 3 + t ^ 3) -
        3 * (s * t ^ 2 + t * s ^ 2) + 2 * (s * t ^ 3 + t * s ^ 3) + (6 / 5) * s * t + 2 / 15 := by
  rfl

@[simp, grind =]
theorem detrendedWienerKernel_apply (s t : ℝ) :
    detrendedWienerKernel s t =
      min s t - (11 / 10) * (s + t) + 2 * (s ^ 2 + t ^ 2) - (s ^ 3 + t ^ 3) -
        3 * (s * t ^ 2 + t * s ^ 2) + 2 * (s * t ^ 3 + t * s ^ 3) + (6 / 5) * s * t + 2 / 15 := by
  rfl

/-- Symmetry of `detrendedWienerKernel`. -/
theorem detrendedWienerKernel_symm (s t : ℝ) :
    detrendedWienerKernel s t = detrendedWienerKernel t s := by
  simp only [detrendedWienerKernel_apply, min_comm s t]; ring

/-- Midpoint diagonal evaluation `k^τ(1 / 2, 1 / 2) = 1 / 12` used in Proof 3 of
`arXiv:2103.13249v1`. -/
@[grind =]
theorem detrendedWienerKernel_half_half : detrendedWienerKernel (1 / 2) (1 / 2) = 1 / 12 := by
  norm_num [detrendedWienerKernel]

/-- Integral orthogonality of `detrendedWienerKernel` to `1` on `[0, 1]`:
`∫₀¹ k^τ(s, t) ds = 0` for all `t ∈ [0, 1]`. -/
theorem integral_detrendedWienerKernel_eq_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, detrendedWienerKernel s t = 0 := by
  let c₀ : ℝ := -(11 / 10) * t + 2 * t ^ 2 - t ^ 3 + 2 / 15
  let c₁ : ℝ := -(11 / 10) - 3 * t ^ 2 + 2 * t ^ 3 + (6 / 5) * t
  let c₂ : ℝ := 2 - 3 * t
  let c₃ : ℝ := -1 + 2 * t
  have hm : IntervalIntegrable (fun s : ℝ ↦ min s t) volume 0 1 :=
    (continuous_id.min continuous_const).intervalIntegrable 0 1
  have hp : IntervalIntegrable (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) volume 0 1 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 3))).intervalIntegrable 0 1
  have heq : (fun s : ℝ ↦ detrendedWienerKernel s t) =
      fun s ↦ min s t + (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) := by
    funext s; simp only [detrendedWienerKernel_apply, c₀, c₁, c₂, c₃]; ring
  rw [heq, intervalIntegral.integral_add hm hp, integral_min_unit ht, integral_cubic_poly]
  dsimp [c₀, c₁, c₂, c₃]; ring

/-- Integral orthogonality of `detrendedWienerKernel` to linear trends on `[0, 1]`:
`∫₀¹ s * k^τ(s, t) ds = 0` for all `t ∈ [0, 1]`. -/
theorem integral_mul_detrendedWienerKernel_eq_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, s * detrendedWienerKernel s t = 0 := by
  let c₁ : ℝ := -(11 / 10) * t + 2 * t ^ 2 - t ^ 3 + 2 / 15
  let c₂ : ℝ := -(11 / 10) - 3 * t ^ 2 + 2 * t ^ 3 + (6 / 5) * t
  let c₃ : ℝ := 2 - 3 * t
  let c₄ : ℝ := -1 + 2 * t
  have hm : IntervalIntegrable (fun s : ℝ ↦ s * min s t) volume 0 1 :=
    (continuous_id.mul (continuous_id.min continuous_const)).intervalIntegrable 0 1
  have hp : IntervalIntegrable
      (fun s : ℝ ↦ c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) volume 0 1 :=
    ((((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 4))).intervalIntegrable 0 1
  have heq : (fun s : ℝ ↦ s * detrendedWienerKernel s t) =
      fun s ↦ s * min s t + (c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) := by
    funext s; simp only [detrendedWienerKernel_apply, c₁, c₂, c₃, c₄]; ring
  rw [heq, intervalIntegral.integral_add hm hp, integral_mul_min_unit ht, integral_quartic_poly]
  dsimp [c₁, c₂, c₃, c₄]; ring

private lemma continuous_detrendedWienerKernel_pair :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ detrendedWienerKernel p.1 p.2) := by
  let fs : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦ p.1.1
  let ft : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦ p.2.1
  have hfs : Continuous fs := continuous_subtype_val.comp continuous_fst
  have hft : Continuous ft := continuous_subtype_val.comp continuous_snd
  have h1 : Continuous (fun p ↦ min (fs p) (ft p) - (11 / 10) * (fs p + ft p)) :=
    (hfs.min hft).sub (continuous_const.mul (hfs.add hft))
  have h2 : Continuous (fun p ↦ 2 * (fs p ^ 2 + ft p ^ 2) - (fs p ^ 3 + ft p ^ 3)) :=
    (continuous_const.mul ((hfs.pow 2).add (hft.pow 2))).sub ((hfs.pow 3).add (hft.pow 3))
  have h3 : Continuous (fun p ↦ 3 * (fs p * ft p ^ 2 + ft p * fs p ^ 2)) :=
    continuous_const.mul ((hfs.mul (hft.pow 2)).add (hft.mul (hfs.pow 2)))
  have h4 : Continuous (fun p ↦
      2 * (fs p * ft p ^ 3 + ft p * fs p ^ 3) + (6 / 5) * fs p * ft p + 2 / 15) :=
    ((continuous_const.mul ((hfs.mul (hft.pow 3)).add (hft.mul (hfs.pow 3)))).add
      ((continuous_const.mul hfs).mul hft)).add continuous_const
  exact (((h1.add h2).sub h3).add h4).congr fun p ↦ by dsimp [detrendedWienerKernel, fs, ft]; ring

/-- Bundled continuous detrended Wiener kernel on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
def detrendedWienerKernelMap : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ detrendedWienerKernel p.1 p.2, continuous_detrendedWienerKernel_pair⟩

/-- Definitional unfolding of `detrendedWienerKernelMap`. -/
theorem detrendedWienerKernelMap_def :
    ⇑detrendedWienerKernelMap =
      fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ detrendedWienerKernel p.1 p.2 := by rfl

@[simp, grind =]
theorem detrendedWienerKernelMap_apply (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    detrendedWienerKernelMap p = detrendedWienerKernel p.1 p.2 := by rfl

/-- Brownian bridge covariance kernel `bridgeKernel s t = min s t - s * t`. -/
def bridgeKernel (s t : ℝ) : ℝ := min s t - s * t

/-- Definitional unfolding of `bridgeKernel`. -/
theorem bridgeKernel_def (s t : ℝ) : bridgeKernel s t = min s t - s * t := by rfl

@[simp, grind =]
theorem bridgeKernel_apply (s t : ℝ) : bridgeKernel s t = min s t - s * t := by rfl

/-- Symmetry of `bridgeKernel`. -/
theorem bridgeKernel_symm (s t : ℝ) : bridgeKernel s t = bridgeKernel t s := by
  simp only [bridgeKernel_apply, min_comm s t, mul_comm s t]

/-- Midpoint diagonal evaluation `bridgeKernel (1 / 2) (1 / 2) = 1 / 4`. -/
@[grind =]
theorem bridgeKernel_half_half : bridgeKernel (1 / 2) (1 / 2) = 1 / 4 := by norm_num [bridgeKernel]

private lemma continuous_bridgeKernel_pair :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ bridgeKernel p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).min
    (continuous_subtype_val.comp continuous_snd)).sub
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))

/-- Bundled continuous Brownian bridge kernel on `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
def bridgeKernelMap : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ bridgeKernel p.1 p.2, continuous_bridgeKernel_pair⟩

/-- Definitional unfolding of `bridgeKernelMap`. -/
theorem bridgeKernelMap_def :
    ⇑bridgeKernelMap = fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ bridgeKernel p.1 p.2 := by
  rfl

@[simp, grind =]
theorem bridgeKernelMap_apply (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    bridgeKernelMap p = bridgeKernel p.1 p.2 := by rfl

end CovarianceKernels

/-! ### Pathwise process definitions and orthogonal-projection identities -/

section PathwiseProcesses

variable {Ω : Type*}

/-- Standard Wiener process restricted to `Set.Icc (0 : ℝ) 1`. -/
def unitWiener (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : ℝ := W ⟨t.1, t.2.1⟩ ω

/-- Definitional unfolding of `unitWiener`. -/
theorem unitWiener_def (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitWiener W t ω = W ⟨t.1, t.2.1⟩ ω := by rfl

@[simp, grind =]
theorem unitWiener_apply (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitWiener W t ω = W ⟨t.1, t.2.1⟩ ω := by rfl

/-- Demeaned Wiener process `W^μ(t) = W(t) - ∫₀¹ W(s) ds` for `t : ℝ`. -/
def demeanedWiener (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  W t.toNNReal ω - ∫ s in (0 : ℝ)..1, W s.toNNReal ω

/-- Definitional unfolding of `demeanedWiener`. -/
theorem demeanedWiener_def (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    demeanedWiener W t ω = W t.toNNReal ω - ∫ s in (0 : ℝ)..1, W s.toNNReal ω := by rfl

@[simp, grind =]
theorem demeanedWiener_apply (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    demeanedWiener W t ω = W t.toNNReal ω - ∫ s in (0 : ℝ)..1, W s.toNNReal ω := by rfl

/-- Demeaned Wiener process restricted to `Set.Icc (0 : ℝ) 1`. -/
def unitDemeanedWiener (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : ℝ :=
  demeanedWiener W t.1 ω

/-- Definitional unfolding of `unitDemeanedWiener`. -/
theorem unitDemeanedWiener_def (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitDemeanedWiener W t ω = demeanedWiener W t.1 ω := by rfl

@[simp, grind =]
theorem unitDemeanedWiener_apply (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitDemeanedWiener W t ω = demeanedWiener W t.1 ω := by rfl

/-- Detrended Wiener process
`W^τ(t) = W(t) + (6t - 4) ∫₀¹ W(s) ds + (6 - 12t) ∫₀¹ s W(s) ds` for `t : ℝ`. -/
def detrendedWiener (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  W t.toNNReal ω + (6 * t - 4) * (∫ s in (0 : ℝ)..1, W s.toNNReal ω) +
    (6 - 12 * t) * (∫ s in (0 : ℝ)..1, s * W s.toNNReal ω)

/-- Definitional unfolding of `detrendedWiener`. -/
theorem detrendedWiener_def (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    detrendedWiener W t ω =
      W t.toNNReal ω + (6 * t - 4) * (∫ s in (0 : ℝ)..1, W s.toNNReal ω) +
        (6 - 12 * t) * (∫ s in (0 : ℝ)..1, s * W s.toNNReal ω) := by rfl

@[simp, grind =]
theorem detrendedWiener_apply (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    detrendedWiener W t ω =
      W t.toNNReal ω + (6 * t - 4) * (∫ s in (0 : ℝ)..1, W s.toNNReal ω) +
        (6 - 12 * t) * (∫ s in (0 : ℝ)..1, s * W s.toNNReal ω) := by rfl

/-- Detrended Wiener process restricted to `Set.Icc (0 : ℝ) 1`. -/
def unitDetrendedWiener (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : ℝ :=
  detrendedWiener W t.1 ω

/-- Definitional unfolding of `unitDetrendedWiener`. -/
theorem unitDetrendedWiener_def (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitDetrendedWiener W t ω = detrendedWiener W t.1 ω := by rfl

@[simp, grind =]
theorem unitDetrendedWiener_apply (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitDetrendedWiener W t ω = detrendedWiener W t.1 ω := by rfl

/-- Brownian bridge `W(t) - t W(1)` on `Set.Icc (0 : ℝ) 1`, defined via the canonical
`ProbabilityTheory.brownianBridge` at horizon `T = 1`. -/
def unitBrownianBridge (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) : ℝ :=
  brownianBridge 1 W ⟨t.1, t.2.1⟩ ω

/-- Definitional unfolding of `unitBrownianBridge`. -/
theorem unitBrownianBridge_def (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitBrownianBridge W t ω = brownianBridge 1 W ⟨t.1, t.2.1⟩ ω := by rfl

@[simp, grind =]
theorem unitBrownianBridge_apply (W : ℝ≥0 → Ω → ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Ω) :
    unitBrownianBridge W t ω = W ⟨t.1, t.2.1⟩ ω - t.1 * W 1 ω := by
  have hle : (⟨t.1, t.2.1⟩ : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp t.2.2
  rw [unitBrownianBridge_def, brownianBridge_of_le zero_lt_one hle, NNReal.coe_one, div_one]
  rfl

/-- **Pathwise orthogonal-projection property of `demeanedWiener`**: if `t ↦ W t ω` is continuous,
then `∫₀¹ W^μ(t, ω) dt = 0`. -/
theorem integral_demeanedWiener_eq_zero {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    ∫ t in (0 : ℝ)..1, demeanedWiener W t ω = 0 := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ W t.toNNReal ω) volume 0 1 :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable 0 1
  simp only [demeanedWiener_apply]
  rw [intervalIntegral.integral_sub hw (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Pathwise zero-mean property of `detrendedWiener`**: if `t ↦ W t ω` is continuous, then
`∫₀¹ W^τ(t, ω) dt = 0`. -/
theorem integral_detrendedWiener_eq_zero {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    ∫ t in (0 : ℝ)..1, detrendedWiener W t ω = 0 := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ W t.toNNReal ω) volume 0 1 :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable 0 1
  set I₀ : ℝ := ∫ s in (0 : ℝ)..1, W s.toNNReal ω
  set I₁ : ℝ := ∫ s in (0 : ℝ)..1, s * W s.toNNReal ω
  have hp : IntervalIntegrable
      (fun t : ℝ ↦ (-4 * I₀ + 6 * I₁) + (6 * I₀ - 12 * I₁) * t + 0 * t ^ 2 + 0 * t ^ 3)
      volume 0 1 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 3))).intervalIntegrable 0 1
  have heq : (fun t : ℝ ↦ detrendedWiener W t ω) = fun t ↦ W t.toNNReal ω +
      ((-4 * I₀ + 6 * I₁) + (6 * I₀ - 12 * I₁) * t + 0 * t ^ 2 + 0 * t ^ 3) := by
    funext t; simp only [detrendedWiener_apply, I₀, I₁]; ring
  rw [heq, intervalIntegral.integral_add hw hp, integral_cubic_poly]
  change I₀ + ((-4 * I₀ + 6 * I₁) + (6 * I₀ - 12 * I₁) / 2 + 0 / 3 + 0 / 4) = 0; ring

/-- **Pathwise trend-orthogonality of `detrendedWiener`**: if `t ↦ W t ω` is continuous, then
`∫₀¹ t * W^τ(t, ω) dt = 0`. -/
theorem integral_mul_detrendedWiener_eq_zero {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    ∫ t in (0 : ℝ)..1, t * detrendedWiener W t ω = 0 := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ t * W t.toNNReal ω) volume 0 1 :=
    (continuous_id.mul (hcont.comp continuous_real_toNNReal)).intervalIntegrable 0 1
  set I₀ : ℝ := ∫ s in (0 : ℝ)..1, W s.toNNReal ω
  set I₁ : ℝ := ∫ s in (0 : ℝ)..1, s * W s.toNNReal ω
  have hp : IntervalIntegrable
      (fun t : ℝ ↦ (-4 * I₀ + 6 * I₁) * t + (6 * I₀ - 12 * I₁) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4)
      volume 0 1 :=
    ((((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 4))).intervalIntegrable 0 1
  have heq : (fun t : ℝ ↦ t * detrendedWiener W t ω) = fun t ↦ t * W t.toNNReal ω +
      ((-4 * I₀ + 6 * I₁) * t + (6 * I₀ - 12 * I₁) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
    funext t; simp only [detrendedWiener_apply, I₀, I₁]; ring
  rw [heq, intervalIntegral.integral_add hw hp, integral_quartic_poly]
  change I₁ + ((-4 * I₀ + 6 * I₁) / 2 + (6 * I₀ - 12 * I₁) / 3 + 0 / 4 + 0 / 5) = 0; ring

end PathwiseProcesses

/-! ### Gaussianity, quadratic-mean continuity, and covariance kernel identifications -/

section StochasticProcesses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private noncomputable def iccToNNReal (t : Set.Icc (0 : ℝ) 1) : ℝ≥0 := ⟨t.1, t.2.1⟩

@[simp]
private lemma coe_iccToNNReal (t : Set.Icc (0 : ℝ) 1) : (iccToNNReal t : ℝ) = t.1 := rfl

private lemma intervalIntegral_smul_toL2_ae_eq (hW : IsBrownianReal W P) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    ⇑(∫ u in (0 : ℝ)..1, ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..1, ψ u * W u.toNNReal ω := by
  let w (n k : ℕ) : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) * ψ ((k : ℝ) / ((n : ℝ) + 1))
  let pt (n k : ℕ) : ℝ≥0 := ((k : ℝ) / ((n : ℝ) + 1)).toNNReal
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      w n k • hW.toIsPreBrownianReal.toL2 (pt n k)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal)) := by
    have hc : Continuous (fun u : ℝ ↦ ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal) :=
      hψ.smul hW.toIsPreBrownianReal.continuous_toL2_toNNReal
    simpa only [w, pt, smul_smul] using tendsto_unitLeftRiemannSum_normed hc
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1),
      w n k • hW.toIsPreBrownianReal.toL2 (pt n k)) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n k * W (pt n k) ω := by
    filter_upwards [lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (w n)
      (fun k ↦ hW.toIsPreBrownianReal.toL2 (pt n k)),
      ae_all_iff.mpr fun k ↦ hW.toIsPreBrownianReal.coeFn_toL2 (pt n k)] with ω hs hk
    rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k]
  filter_upwards [hW.cont, hφ_ae, ae_all_iff.mpr hcoe_n] with ω hcont hω_L2 hω_coe
  have hpath := (tendsto_unitLeftRiemannSum_normed
    (hψ.mul (hcont.comp continuous_real_toNNReal))).comp hφ_mono.tendsto_atTop
  refine tendsto_nhds_unique (by simpa only [hω_coe] using hω_L2) ?_
  simpa only [Function.comp_def, Pi.mul_apply, smul_eq_mul, w, pt, mul_assoc] using hpath

private lemma inner_toL2_intervalIntegral_smul (hW : IsPreBrownianReal W P) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (t : Set.Icc (0 : ℝ) 1) :
    ⟪hW.toL2 (iccToNNReal t), ∫ u in (0 : ℝ)..1, ψ u • hW.toL2 u.toNNReal⟫_ℝ =
      ∫ u in (0 : ℝ)..1, ψ u * min u t.1 := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ ψ u • hW.toL2 u.toNNReal) volume 0 1 :=
    (hψ.smul hW.continuous_toL2_toNNReal).intervalIntegrable 0 1
  change (innerSL ℝ (hW.toL2 (iccToNNReal t))) (∫ u in (0 : ℝ)..1, ψ u • hW.toL2 u.toNNReal) = _
  rw [← (innerSL ℝ (hW.toL2 (iccToNNReal t))).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  change ⟪hW.toL2 (iccToNNReal t), ψ u • hW.toL2 u.toNNReal⟫_ℝ = _
  rw [inner_smul_right, hW.inner_toL2, NNReal.coe_min, coe_iccToNNReal,
    Real.coe_toNNReal u hu.1, min_comm t.1 u]

private lemma inner_intervalIntegral_smul_toL2 (hW : IsPreBrownianReal W P) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    ⟪∫ u in (0 : ℝ)..1, ψ₁ u • hW.toL2 u.toNNReal,
      ∫ v in (0 : ℝ)..1, ψ₂ v • hW.toL2 v.toNNReal⟫_ℝ =
      ∫ u in (0 : ℝ)..1, ψ₁ u * ∫ v in (0 : ℝ)..1, ψ₂ v * min v u := by
  let J₂ : Lp ℝ 2 P := ∫ v in (0 : ℝ)..1, ψ₂ v • hW.toL2 v.toNNReal
  have hint : IntervalIntegrable (fun u : ℝ ↦ ψ₁ u • hW.toL2 u.toNNReal) volume 0 1 :=
    (hψ₁.smul hW.continuous_toL2_toNNReal).intervalIntegrable 0 1
  rw [real_inner_comm]
  change (innerSL ℝ J₂) (∫ u in (0 : ℝ)..1, ψ₁ u • hW.toL2 u.toNNReal) = _
  rw [← (innerSL ℝ J₂).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  change ⟪J₂, ψ₁ u • hW.toL2 u.toNNReal⟫_ℝ = _
  have hu_eq : u.toNNReal = iccToNNReal ⟨u, hu⟩ := by ext; exact Real.coe_toNNReal u hu.1
  rw [inner_smul_right, real_inner_comm (hW.toL2 u.toNNReal) J₂, hu_eq]
  exact congrArg (ψ₁ u * ·) (inner_toL2_intervalIntegral_smul hW hψ₂ ⟨u, hu⟩)

private lemma inner_I0_I0 (hW : IsPreBrownianReal W P) :
    ⟪∫ u in (0 : ℝ)..1, hW.toL2 u.toNNReal, ∫ v in (0 : ℝ)..1, hW.toL2 v.toNNReal⟫_ℝ = 1 / 3 := by
  have h := inner_intervalIntegral_smul_toL2 hW (ψ₁ := fun _ ↦ (1 : ℝ)) (ψ₂ := fun _ ↦ (1 : ℝ))
    continuous_const continuous_const
  simp only [one_smul, one_mul] at h; rw [h]
  have hc : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, min v u) =
      ∫ u in (0 : ℝ)..1, ((0 : ℝ) + 1 * u + (-1 / 2) * u ^ 2 + 0 * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; rw [integral_min_unit hu]; ring
  rw [hc, integral_cubic_poly]; ring

private lemma inner_I0_I1 (hW : IsPreBrownianReal W P) :
    ⟪∫ u in (0 : ℝ)..1, hW.toL2 u.toNNReal, ∫ v in (0 : ℝ)..1, v • hW.toL2 v.toNNReal⟫_ℝ =
      5 / 24 := by
  have h := inner_intervalIntegral_smul_toL2 hW (ψ₁ := fun _ ↦ (1 : ℝ)) (ψ₂ := id)
    continuous_const continuous_id
  simp only [one_smul, one_mul, id_eq] at h; rw [h]
  have hc : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, v * min v u) =
      ∫ u in (0 : ℝ)..1, ((0 : ℝ) + (1 / 2) * u + 0 * u ^ 2 + (-1 / 6) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; rw [integral_mul_min_unit hu]; ring
  rw [hc, integral_cubic_poly]; ring

private lemma inner_I1_I1 (hW : IsPreBrownianReal W P) :
    ⟪∫ u in (0 : ℝ)..1, u • hW.toL2 u.toNNReal, ∫ v in (0 : ℝ)..1, v • hW.toL2 v.toNNReal⟫_ℝ =
      2 / 15 := by
  have h := inner_intervalIntegral_smul_toL2 hW (ψ₁ := id) (ψ₂ := id) continuous_id continuous_id
  simp only [id_eq] at h; rw [h]
  have hc : (∫ u in (0 : ℝ)..1, u * ∫ v in (0 : ℝ)..1, v * min v u) =
      ∫ u in (0 : ℝ)..1, ((0 : ℝ) * u + (1 / 2) * u ^ 2 + 0 * u ^ 3 + (-1 / 6) * u ^ 4) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; rw [integral_mul_min_unit hu]; ring
  rw [hc, integral_quartic_poly]; ring

/-- Under `IsPreBrownianReal W P`, `unitWiener W` is a Gaussian process on `[0, 1]`. -/
theorem IsPreBrownianReal.isGaussianProcess_unitWiener (hW : IsPreBrownianReal W P) :
    IsGaussianProcess (unitWiener W) P :=
  hW.isGaussianProcess.comp_right iccToNNReal

/-- Zero mean of `unitWiener W` under `IsPreBrownianReal W P`. -/
theorem IsPreBrownianReal.integral_unitWiener (hW : IsPreBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    ∫ ω, unitWiener W t ω ∂P = 0 :=
  hW.integral_eval (iccToNNReal t)

private lemma processL2_unitWiener_eq (hW : IsPreBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    processL2 (IsPreBrownianReal.isGaussianProcess_unitWiener hW) t = hW.toL2 (iccToNNReal t) :=
  Lp.ext_iff.mpr <| (coeFn_processL2 (IsPreBrownianReal.isGaussianProcess_unitWiener hW) t).trans
    (hW.coeFn_toL2 (iccToNNReal t)).symm

/-- Quadratic-mean continuity of `unitWiener W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsPreBrownianReal.continuous_processL2_unitWiener (hW : IsPreBrownianReal W P) :
    Continuous (processL2 (IsPreBrownianReal.isGaussianProcess_unitWiener hW)) := by
  have heq : processL2 (IsPreBrownianReal.isGaussianProcess_unitWiener hW) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ hW.toL2 (iccToNNReal t) := funext (processL2_unitWiener_eq hW)
  rw [heq]
  exact hW.continuous_toL2.comp (Continuous.subtype_mk continuous_subtype_val _)

/-- **Covariance kernel of `unitWiener W`**: `processCovKernel` equals `wienerKernelMap`. -/
theorem IsPreBrownianReal.processCovKernel_unitWiener (hW : IsPreBrownianReal W P) :
    processCovKernel (IsPreBrownianReal.isGaussianProcess_unitWiener hW)
      (IsPreBrownianReal.continuous_processL2_unitWiener hW) =
      wienerKernelMap := by
  ext ⟨s, t⟩
  rw [processCovKernel_apply, processL2_unitWiener_eq hW s, processL2_unitWiener_eq hW t,
    hW.inner_toL2, NNReal.coe_min, coe_iccToNNReal, coe_iccToNNReal]
  simp [wienerKernelMap_apply, wienerKernel_apply]

/-- Under `IsBrownianReal W P`, `unitWiener W` has covariance kernel `wienerKernelMap`. -/
theorem IsBrownianReal.processCovKernel_unitWiener (hW : IsBrownianReal W P) :
    processCovKernel (IsPreBrownianReal.isGaussianProcess_unitWiener hW.toIsPreBrownianReal)
      (IsPreBrownianReal.continuous_processL2_unitWiener hW.toIsPreBrownianReal) = wienerKernelMap
        :=
  IsPreBrownianReal.processCovKernel_unitWiener hW.toIsPreBrownianReal

/-- Almost-sure sample-path continuity of `unitWiener W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsBrownianReal.ae_continuous_unitWiener (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ unitWiener W t ω) := by
  filter_upwards [hW.cont] with ω hcont
  exact hcont.comp (Continuous.subtype_mk continuous_subtype_val _)

/-- Under `IsPreBrownianReal W P`, `unitBrownianBridge W` is a Gaussian process on `[0, 1]`. -/
theorem IsPreBrownianReal.isGaussianProcess_unitBrownianBridge (hW : IsPreBrownianReal W P) :
    IsGaussianProcess (unitBrownianBridge W) P :=
  (isGaussianProcess_brownianBridge hW 1).comp_right iccToNNReal

/-- Zero mean of `unitBrownianBridge W` under `IsPreBrownianReal W P`. -/
theorem IsPreBrownianReal.integral_unitBrownianBridge (hW : IsPreBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    ∫ ω, unitBrownianBridge W t ω ∂P = 0 :=
  integral_brownianBridge hW 1 (iccToNNReal t)

private lemma processL2_unitBrownianBridge_eq (hW : IsPreBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    processL2 (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW) t =
      hW.toL2 (iccToNNReal t) - t.1 • hW.toL2 1 := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_processL2 (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW) t,
    Lp.coeFn_sub (hW.toL2 (iccToNNReal t)) (t.1 • hW.toL2 1),
    hW.coeFn_toL2 (iccToNNReal t), Lp.coeFn_smul t.1 (hW.toL2 1), hW.coeFn_toL2 1]
    with ω hp hsub ht hsmul h1
  rw [hp, hsub, Pi.sub_apply, ht, hsmul, Pi.smul_apply, smul_eq_mul, h1, unitBrownianBridge_apply]
  rfl

/-- Quadratic-mean continuity of `unitBrownianBridge W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsPreBrownianReal.continuous_processL2_unitBrownianBridge (hW : IsPreBrownianReal W P) :
    Continuous (processL2 (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)) := by
  have heq : processL2 (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ hW.toL2 (iccToNNReal t) - t.1 • hW.toL2 1 :=
    funext (processL2_unitBrownianBridge_eq hW)
  rw [heq]
  exact (hW.continuous_toL2.comp (Continuous.subtype_mk continuous_subtype_val _)).sub
    (continuous_subtype_val.smul continuous_const)

/-- **Covariance kernel of `unitBrownianBridge W`**: `processCovKernel` equals `bridgeKernelMap`.
-/
theorem IsPreBrownianReal.processCovKernel_unitBrownianBridge (hW : IsPreBrownianReal W P) :
    processCovKernel (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW)
      (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW) = bridgeKernelMap := by
  ext ⟨s, t⟩
  rw [processCovKernel_apply, processL2_unitBrownianBridge_eq hW s,
    processL2_unitBrownianBridge_eq hW t, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    hW.inner_toL2 (iccToNNReal s) (iccToNNReal t), hW.inner_toL2 (iccToNNReal s) 1,
    hW.inner_toL2 1 (iccToNNReal t), hW.inner_toL2 1 1]
  have hs1 : min (iccToNNReal s) 1 = iccToNNReal s := min_eq_left (NNReal.coe_le_coe.mp s.2.2)
  have ht1 : min (1 : ℝ≥0) (iccToNNReal t) = iccToNNReal t :=
    min_eq_right (NNReal.coe_le_coe.mp t.2.2)
  rw [hs1, ht1, min_self, NNReal.coe_min, coe_iccToNNReal, coe_iccToNNReal]
  simp only [NNReal.coe_one, bridgeKernelMap_apply, bridgeKernel_apply]; ring

/-- Under `IsBrownianReal W P`, `unitBrownianBridge W` has covariance kernel `bridgeKernelMap`. -/
theorem IsBrownianReal.processCovKernel_unitBrownianBridge (hW : IsBrownianReal W P) :
    processCovKernel (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge hW.toIsPreBrownianReal)
      (IsPreBrownianReal.continuous_processL2_unitBrownianBridge hW.toIsPreBrownianReal) =
        bridgeKernelMap :=
  IsPreBrownianReal.processCovKernel_unitBrownianBridge hW.toIsPreBrownianReal

/-- Almost-sure sample-path continuity of `unitBrownianBridge W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsBrownianReal.ae_continuous_unitBrownianBridge (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ unitBrownianBridge W t ω) := by
  filter_upwards [ae_continuous_brownianBridge hW 1] with ω hcont
  exact hcont.comp (Continuous.subtype_mk continuous_subtype_val _)

private lemma unitDemeanedWiener_ae_eq_L2 (hW : IsBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    unitDemeanedWiener W t =ᵐ[P]
      ⇑(hW.toIsPreBrownianReal.toL2 (iccToNNReal t) -
        ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal) := by
  have hI0 := intervalIntegral_smul_toL2_ae_eq hW (ψ := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_smul, one_mul] at hI0
  have ht_eq : (t : ℝ).toNNReal = iccToNNReal t := by ext; exact Real.coe_toNNReal t.1 t.2.1
  filter_upwards [Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (iccToNNReal t))
    (∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal),
    hW.toIsPreBrownianReal.coeFn_toL2 (iccToNNReal t), hI0] with ω hsub ht h0
  rw [unitDemeanedWiener_apply, demeanedWiener_apply, ht_eq, hsub, Pi.sub_apply, ht, h0]

/-- **Gaussianity of `unitDemeanedWiener W`** under `IsBrownianReal W P`. -/
theorem IsBrownianReal.isGaussianProcess_unitDemeanedWiener (hW : IsBrownianReal W P) :
    IsGaussianProcess (unitDemeanedWiener W) P where
  hasGaussianLaw I := by
    classical
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    let X_I : Ω → (I → ℝ) := fun ω ↦ I.restrict (unitDemeanedWiener W · ω)
    have hX_I_aemeas : AEMeasurable X_I P := AEMeasurable.of_eval fun i ↦
      ((Lp.memLp _).ae_eq (unitDemeanedWiener_ae_eq_L2 hW i.1).symm).aestronglyMeasurable
        |>.aemeasurable
    refine ⟨hX_I_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i (1 : ℝ))
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let approx (t : Set.Icc (0 : ℝ) 1) (n : ℕ) (ω : Ω) : ℝ :=
      W (iccToNNReal t) ω - ∑ k ∈ Finset.range (n + 1),
        ((1 : ℝ) / ((n : ℝ) + 1)) * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω
    let approxL2 (t : Set.Icc (0 : ℝ) 1) (n : ℕ) : Lp ℝ 2 P :=
      hW.toIsPreBrownianReal.toL2 (iccToNNReal t) - ∑ k ∈ Finset.range (n + 1),
        ((1 : ℝ) / ((n : ℝ) + 1)) •
          hW.toIsPreBrownianReal.toL2 ((k : ℝ) / ((n : ℝ) + 1)).toNNReal
    have hG_approx (n : ℕ) : IsGaussianProcess (fun t ↦ approx t n) P := by
      refine hW.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
      let grid := (Finset.range (n + 1)).image fun k : ℕ ↦ ((k : ℝ) / ((n : ℝ) + 1)).toNNReal
      let J : Finset ℝ≥0 := insert (iccToNNReal t) grid
      let K : (J → ℝ) →L[ℝ] ℝ :=
        { toFun x := x ⟨iccToNNReal t, Finset.mem_insert_self _ _⟩ -
            ∑ k ∈ (Finset.range (n + 1)).attach, ((1 : ℝ) / ((n : ℝ) + 1)) *
              x ⟨((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩
          map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' r x := by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : ∑ k ∈ (Finset.range (n + 1)).attach,
                ((1 : ℝ) / ((n : ℝ) + 1)) * (r * x ⟨((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal,
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩) =
                r * ∑ k ∈ (Finset.range (n + 1)).attach,
                  ((1 : ℝ) / ((n : ℝ) + 1)) * x ⟨((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal,
                    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring }
      refine ⟨J, K, fun ω ↦ ?_⟩
      change W (iccToNNReal t) ω - ∑ k ∈ Finset.range (n + 1),
          ((1 : ℝ) / ((n : ℝ) + 1)) * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω =
        W (iccToNNReal t) ω - ∑ k ∈ (Finset.range (n + 1)).attach,
          ((1 : ℝ) / ((n : ℝ) + 1)) * W ((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal ω
      rw [Finset.sum_attach (Finset.range (n + 1))
        (fun k ↦ ((1 : ℝ) / ((n : ℝ) + 1)) * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω)]
    let Z_seq : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : I, c i * approx i.1 n ω
    let Z_seq_L2 : ℕ → Lp ℝ 2 P := fun n ↦ ∑ i : I, c i • approxL2 i.1 n
    let Z_L2 : Lp ℝ 2 P := ∑ i : I, c i • (hW.toIsPreBrownianReal.toL2 (iccToNNReal i.1) -
      ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal)
    have hG_seq (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
      simpa only [Z_seq, smul_eq_mul, Function.comp_apply] using
        (((hG_approx n).comp_right (fun i : I ↦ i.1)).smul c).hasGaussianLaw_fun_sum
          (I := Finset.univ)
    have hmean_seq (n : ℕ) : P[Z_seq n] = 0 := by
      have hint_a (i : I) : Integrable (approx i.1 n) P :=
        (hW.toIsPreBrownianReal.integrable_eval (iccToNNReal i.1)).sub <|
          integrable_finsetSum _ fun k _ ↦ (hW.toIsPreBrownianReal.integrable_eval _).const_mul _
      rw [integral_finsetSum _ fun i _ ↦ (hint_a i).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      have hsub_i : ∫ ω, approx i.1 n ω ∂P =
          (∫ ω, W (iccToNNReal i.1) ω ∂P) -
            ∫ ω, ∑ k ∈ Finset.range (n + 1),
              ((1 : ℝ) / ((n : ℝ) + 1)) * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω ∂P :=
        integral_sub (hW.toIsPreBrownianReal.integrable_eval (iccToNNReal i.1))
          (integrable_finsetSum _ fun k _ ↦ (hW.toIsPreBrownianReal.integrable_eval _).const_mul _)
      rw [hsub_i, integral_finsetSum _ fun k _ ↦
        (hW.toIsPreBrownianReal.integrable_eval _).const_mul _]
      simp [integral_const_mul, hW.toIsPreBrownianReal.integral_eval]
    have hcoe_approx (t : Set.Icc (0 : ℝ) 1) (n : ℕ) : ⇑(approxL2 t n) =ᵐ[P] approx t n := by
      filter_upwards [Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (iccToNNReal t)) _,
        hW.toIsPreBrownianReal.coeFn_toL2 (iccToNNReal t),
        lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (fun _ ↦ (1 : ℝ) / ((n : ℝ) + 1))
          (fun k ↦ hW.toIsPreBrownianReal.toL2 ((k : ℝ) / ((n : ℝ) + 1)).toNNReal),
        ae_all_iff.mpr fun k : ℕ ↦
          hW.toIsPreBrownianReal.coeFn_toL2 ((k : ℝ) / ((n : ℝ) + 1)).toNNReal]
        with ω hsub ht hsum hk
      rw [hsub, Pi.sub_apply, ht, hsum]
      exact congrArg (W (iccToNNReal t) ω - ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hk k])
    have hZ_coe (n : ℕ) : ⇑(Z_seq_L2 n) =ᵐ[P] Z_seq n := by
      filter_upwards [lp_coeFn_finsetSum_smul (Finset.univ : Finset I) c
        (fun i ↦ approxL2 i.1 n), ae_all_iff.mpr fun i : I ↦ hcoe_approx i.1 n] with ω hs hi
      rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hi i]
    have hvar_seq (n : ℕ) : Var[Z_seq n; P] = ‖Z_seq_L2 n‖ ^ 2 := by
      rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n]; simp only [sub_zero]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hZ_coe n] with ω hω; simp [hω, pow_two]
    have hlim_L2 : Tendsto Z_seq_L2 atTop (𝓝 Z_L2) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.smul <| tendsto_const_nhds.sub <|
        tendsto_unitLeftRiemannSum_normed hW.toIsPreBrownianReal.continuous_toL2_toNNReal
    have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (L (X_I ω))) := by
      filter_upwards [hW.cont] with ω hcont
      rw [hL_eq (X_I ω)]
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul ?_
      have ht_eq : (i.1 : ℝ).toNNReal = iccToNNReal i.1 := by
        ext; exact Real.coe_toNNReal i.1.1 i.1.2.1
      simp only [X_I, Finset.restrict_def, unitDemeanedWiener_apply, demeanedWiener_apply, ht_eq]
      exact tendsto_const_nhds.sub <|
        tendsto_unitLeftRiemannSum_normed (hcont.comp continuous_real_toNNReal)
    refine ⟨0, (‖Z_L2‖ ^ 2).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_I_aemeas]
    exact map_eq_gaussianReal_of_tendsto_ae (sq_nonneg _) hG_seq hmean_seq
      (by simp_rw [hvar_seq]; exact (hlim_L2.norm).pow 2) htend_ae

private lemma processL2_unitDemeanedWiener_eq (hW : IsBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW) t =
      hW.toIsPreBrownianReal.toL2 (iccToNNReal t) -
        ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal :=
  Lp.ext_iff.mpr <|
    (coeFn_processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW) t).trans
    (unitDemeanedWiener_ae_eq_L2 hW t)

/-- Zero mean of `unitDemeanedWiener W` under `IsBrownianReal W P`. -/
theorem IsBrownianReal.integral_unitDemeanedWiener (hW : IsBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    ∫ ω, unitDemeanedWiener W t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  let oneL2 : Lp ℝ 2 P := h1.toLp (fun _ ↦ (1 : ℝ))
  have hinner_eq (v : Lp ℝ 2 P) : ⟪oneL2, v⟫_ℝ = ∫ ω, v ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with ω hω
    simp only [oneL2, RCLike.inner_apply, conj_trivial, hω, mul_one]
  rw [← integral_congr_ae (coeFn_processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
    t),
    ← hinner_eq, processL2_unitDemeanedWiener_eq hW t, inner_sub_right]
  have hWt : ⟪oneL2, hW.toIsPreBrownianReal.toL2 (iccToNNReal t)⟫_ℝ = 0 := by
    rw [hinner_eq, integral_congr_ae (hW.toIsPreBrownianReal.coeFn_toL2 (iccToNNReal t)),
      hW.toIsPreBrownianReal.integral_eval]
  have hI0 : ⟪oneL2, ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = 0 := by
    have hint : IntervalIntegrable (fun u : ℝ ↦ hW.toIsPreBrownianReal.toL2 u.toNNReal)
        volume 0 1 :=
      hW.toIsPreBrownianReal.continuous_toL2_toNNReal.intervalIntegrable 0 1
    change (innerSL ℝ oneL2) (∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal) = 0
    rw [← (innerSL ℝ oneL2).intervalIntegral_comp_comm hint]
    have hz (u : ℝ) : (innerSL ℝ oneL2) (hW.toIsPreBrownianReal.toL2 u.toNNReal) = 0 := by
      change ⟪oneL2, hW.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = 0
      rw [hinner_eq, integral_congr_ae (hW.toIsPreBrownianReal.coeFn_toL2 u.toNNReal),
        hW.toIsPreBrownianReal.integral_eval]
    simp [hz]
  rw [hWt, hI0, sub_zero]

/-- Quadratic-mean continuity of `unitDemeanedWiener W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsBrownianReal.continuous_processL2_unitDemeanedWiener (hW : IsBrownianReal W P) :
    Continuous (processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)) := by
  have heq : processL2 (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ hW.toIsPreBrownianReal.toL2 (iccToNNReal t) -
        ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal :=
    funext (processL2_unitDemeanedWiener_eq hW)
  rw [heq]
  exact (hW.toIsPreBrownianReal.continuous_toL2.comp
    (Continuous.subtype_mk continuous_subtype_val _)).sub continuous_const

/-- **Covariance kernel of `unitDemeanedWiener W`**: `processCovKernel` equals
`demeanedWienerKernelMap`. -/
theorem IsBrownianReal.processCovKernel_unitDemeanedWiener (hW : IsBrownianReal W P) :
    processCovKernel (IsBrownianReal.isGaussianProcess_unitDemeanedWiener hW)
      (IsBrownianReal.continuous_processL2_unitDemeanedWiener hW) = demeanedWienerKernelMap := by
  ext ⟨s, t⟩
  rw [processCovKernel_apply, processL2_unitDemeanedWiener_eq hW s,
    processL2_unitDemeanedWiener_eq hW t, inner_sub_left, inner_sub_right, inner_sub_right,
    hW.toIsPreBrownianReal.inner_toL2 (iccToNNReal s) (iccToNNReal t)]
  have hs0 : ⟪hW.toIsPreBrownianReal.toL2 (iccToNNReal s),
      ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = s.1 - s.1 ^ 2 / 2 := by
    have h := inner_toL2_intervalIntegral_smul hW.toIsPreBrownianReal
      (ψ := fun _ ↦ (1 : ℝ)) continuous_const s
    simp only [one_smul, one_mul] at h; exact h.trans (integral_min_unit s.2)
  have ht0 : ⟪∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal,
      hW.toIsPreBrownianReal.toL2 (iccToNNReal t)⟫_ℝ = t.1 - t.1 ^ 2 / 2 := by
    rw [real_inner_comm]
    have h := inner_toL2_intervalIntegral_smul hW.toIsPreBrownianReal
      (ψ := fun _ ↦ (1 : ℝ)) continuous_const t
    simp only [one_smul, one_mul] at h; exact h.trans (integral_min_unit t.2)
  rw [hs0, ht0, inner_I0_I0 hW.toIsPreBrownianReal, NNReal.coe_min, coe_iccToNNReal,
    coe_iccToNNReal]
  simp only [demeanedWienerKernelMap_apply, demeanedWienerKernel_apply]; ring

/-- Almost-sure sample-path continuity of `unitDemeanedWiener W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsBrownianReal.ae_continuous_unitDemeanedWiener (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ unitDemeanedWiener W t ω) := by
  filter_upwards [hW.cont] with ω hcont
  exact ((hcont.comp continuous_real_toNNReal).comp continuous_subtype_val).sub continuous_const

private lemma unitDetrendedWiener_ae_eq_L2 (hW : IsBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    unitDetrendedWiener W t =ᵐ[P]
      ⇑(hW.toIsPreBrownianReal.toL2 (iccToNNReal t) +
        (6 * t.1 - 4) • (∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal) +
        (6 - 12 * t.1) • (∫ u in (0 : ℝ)..1, u • hW.toIsPreBrownianReal.toL2 u.toNNReal)) := by
  let I₀ : Lp ℝ 2 P := ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal
  let I₁ : Lp ℝ 2 P := ∫ u in (0 : ℝ)..1, u • hW.toIsPreBrownianReal.toL2 u.toNNReal
  have hI0 := intervalIntegral_smul_toL2_ae_eq hW (ψ := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_smul, one_mul] at hI0
  have hI1 := intervalIntegral_smul_toL2_ae_eq hW (ψ := id) continuous_id
  simp only [id_eq] at hI1
  have ht_eq : (t : ℝ).toNNReal = iccToNNReal t := by ext; exact Real.coe_toNNReal t.1 t.2.1
  filter_upwards [Lp.coeFn_add (hW.toIsPreBrownianReal.toL2 (iccToNNReal t) + (6 * t.1 - 4) • I₀)
      ((6 - 12 * t.1) • I₁),
    Lp.coeFn_add (hW.toIsPreBrownianReal.toL2 (iccToNNReal t)) ((6 * t.1 - 4) • I₀),
    Lp.coeFn_smul (6 * t.1 - 4) I₀, Lp.coeFn_smul (6 - 12 * t.1) I₁,
    hW.toIsPreBrownianReal.coeFn_toL2 (iccToNNReal t), hI0, hI1]
    with ω hadd1 hadd2 hsm0 hsm1 ht h0 h1
  rw [unitDetrendedWiener_apply, detrendedWiener_apply, ht_eq, hadd1, Pi.add_apply, hadd2,
    Pi.add_apply, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ht]
  have h0' : ⇑I₀ ω = ∫ u in (0 : ℝ)..1, W u.toNNReal ω := h0
  have h1' : ⇑I₁ ω = ∫ u in (0 : ℝ)..1, u * W u.toNNReal ω := h1
  rw [h0', h1']

/-- **Gaussianity of `unitDetrendedWiener W`** under `IsBrownianReal W P`. -/
theorem IsBrownianReal.isGaussianProcess_unitDetrendedWiener (hW : IsBrownianReal W P) :
    IsGaussianProcess (unitDetrendedWiener W) P where
  hasGaussianLaw I := by
    classical
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    let X_I : Ω → (I → ℝ) := fun ω ↦ I.restrict (unitDetrendedWiener W · ω)
    have hX_I_aemeas : AEMeasurable X_I P := AEMeasurable.of_eval fun i ↦
      ((Lp.memLp _).ae_eq (unitDetrendedWiener_ae_eq_L2 hW i.1).symm).aestronglyMeasurable
        |>.aemeasurable
    refine ⟨hX_I_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i (1 : ℝ))
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let wτ (t : Set.Icc (0 : ℝ) 1) (n k : ℕ) : ℝ :=
      ((1 : ℝ) / ((n : ℝ) + 1)) *
        ((6 * t.1 - 4) + (6 - 12 * t.1) * ((k : ℝ) / ((n : ℝ) + 1)))
    let approx (t : Set.Icc (0 : ℝ) 1) (n : ℕ) (ω : Ω) : ℝ :=
      W (iccToNNReal t) ω + ∑ k ∈ Finset.range (n + 1),
        wτ t n k * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω
    let approxL2 (t : Set.Icc (0 : ℝ) 1) (n : ℕ) : Lp ℝ 2 P :=
      hW.toIsPreBrownianReal.toL2 (iccToNNReal t) + ∑ k ∈ Finset.range (n + 1),
        wτ t n k • hW.toIsPreBrownianReal.toL2 ((k : ℝ) / ((n : ℝ) + 1)).toNNReal
    have hG_approx (n : ℕ) : IsGaussianProcess (fun t ↦ approx t n) P := by
      refine hW.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
      let grid := (Finset.range (n + 1)).image fun k : ℕ ↦ ((k : ℝ) / ((n : ℝ) + 1)).toNNReal
      let J : Finset ℝ≥0 := insert (iccToNNReal t) grid
      let K : (J → ℝ) →L[ℝ] ℝ :=
        { toFun x := x ⟨iccToNNReal t, Finset.mem_insert_self _ _⟩ +
            ∑ k ∈ (Finset.range (n + 1)).attach, wτ t n k.1 *
              x ⟨((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩
          map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' r x := by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : ∑ k ∈ (Finset.range (n + 1)).attach,
                wτ t n k.1 * (r * x ⟨((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal,
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩) =
                r * ∑ k ∈ (Finset.range (n + 1)).attach,
                  wτ t n k.1 * x ⟨((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal,
                    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring }
      refine ⟨J, K, fun ω ↦ ?_⟩
      change W (iccToNNReal t) ω + ∑ k ∈ Finset.range (n + 1),
          wτ t n k * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω =
        W (iccToNNReal t) ω + ∑ k ∈ (Finset.range (n + 1)).attach,
          wτ t n k.1 * W ((k.1 : ℝ) / ((n : ℝ) + 1)).toNNReal ω
      rw [Finset.sum_attach (Finset.range (n + 1))
        (fun k ↦ wτ t n k * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω)]
    let Z_seq : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : I, c i * approx i.1 n ω
    let Z_seq_L2 : ℕ → Lp ℝ 2 P := fun n ↦ ∑ i : I, c i • approxL2 i.1 n
    let Z_L2 : Lp ℝ 2 P := ∑ i : I, c i •
      (hW.toIsPreBrownianReal.toL2 (iccToNNReal i.1) +
        ∫ u in (0 : ℝ)..1, ((6 * i.1.1 - 4) + (6 - 12 * i.1.1) * u) •
          hW.toIsPreBrownianReal.toL2 u.toNNReal)
    have hG_seq (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
      simpa only [Z_seq, smul_eq_mul, Function.comp_apply] using
        (((hG_approx n).comp_right (fun i : I ↦ i.1)).smul c).hasGaussianLaw_fun_sum
          (I := Finset.univ)
    have hmean_seq (n : ℕ) : P[Z_seq n] = 0 := by
      have hint_a (i : I) : Integrable (approx i.1 n) P :=
        (hW.toIsPreBrownianReal.integrable_eval (iccToNNReal i.1)).add <|
          integrable_finsetSum _ fun k _ ↦ (hW.toIsPreBrownianReal.integrable_eval _).const_mul _
      rw [integral_finsetSum _ fun i _ ↦ (hint_a i).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      have hadd_i : ∫ ω, approx i.1 n ω ∂P =
          (∫ ω, W (iccToNNReal i.1) ω ∂P) +
            ∫ ω, ∑ k ∈ Finset.range (n + 1),
              wτ i.1 n k * W ((k : ℝ) / ((n : ℝ) + 1)).toNNReal ω ∂P :=
        integral_add (hW.toIsPreBrownianReal.integrable_eval (iccToNNReal i.1))
          (integrable_finsetSum _ fun k _ ↦ (hW.toIsPreBrownianReal.integrable_eval _).const_mul _)
      rw [hadd_i, integral_finsetSum _ fun k _ ↦
        (hW.toIsPreBrownianReal.integrable_eval _).const_mul _]
      simp [integral_const_mul, hW.toIsPreBrownianReal.integral_eval]
    have hcoe_approx (t : Set.Icc (0 : ℝ) 1) (n : ℕ) : ⇑(approxL2 t n) =ᵐ[P] approx t n := by
      filter_upwards [Lp.coeFn_add (hW.toIsPreBrownianReal.toL2 (iccToNNReal t)) _,
        hW.toIsPreBrownianReal.coeFn_toL2 (iccToNNReal t),
        lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (wτ t n)
          (fun k ↦ hW.toIsPreBrownianReal.toL2 ((k : ℝ) / ((n : ℝ) + 1)).toNNReal),
        ae_all_iff.mpr fun k : ℕ ↦
          hW.toIsPreBrownianReal.coeFn_toL2 ((k : ℝ) / ((n : ℝ) + 1)).toNNReal]
        with ω hadd ht hsum hk
      rw [hadd, Pi.add_apply, ht, hsum]
      exact congrArg (W (iccToNNReal t) ω + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hk k])
    have hZ_coe (n : ℕ) : ⇑(Z_seq_L2 n) =ᵐ[P] Z_seq n := by
      filter_upwards [lp_coeFn_finsetSum_smul (Finset.univ : Finset I) c
        (fun i ↦ approxL2 i.1 n), ae_all_iff.mpr fun i : I ↦ hcoe_approx i.1 n] with ω hs hi
      rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hi i]
    have hvar_seq (n : ℕ) : Var[Z_seq n; P] = ‖Z_seq_L2 n‖ ^ 2 := by
      rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n]; simp only [sub_zero]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hZ_coe n] with ω hω; simp [hω, pow_two]
    have hlim_L2 : Tendsto Z_seq_L2 atTop (𝓝 Z_L2) := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.smul <| tendsto_const_nhds.add ?_
      have hc : Continuous (fun u : ℝ ↦ ((6 * i.1.1 - 4) + (6 - 12 * i.1.1) * u) •
          hW.toIsPreBrownianReal.toL2 u.toNNReal) :=
        (continuous_const.add (continuous_const.mul continuous_id)).smul
          hW.toIsPreBrownianReal.continuous_toL2_toNNReal
      simpa only [wτ, smul_smul] using tendsto_unitLeftRiemannSum_normed hc
    have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (L (X_I ω))) := by
      filter_upwards [hW.cont] with ω hcont
      rw [hL_eq (X_I ω)]
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul ?_
      have ht_eq : (i.1 : ℝ).toNNReal = iccToNNReal i.1 := by
        ext; exact Real.coe_toNNReal i.1.1 i.1.2.1
      have hcw : Continuous (fun u : ℝ ↦ W u.toNNReal ω) := hcont.comp continuous_real_toNNReal
      have hint_eq : (6 * i.1.1 - 4) * (∫ s in (0 : ℝ)..1, W s.toNNReal ω) +
          (6 - 12 * i.1.1) * (∫ s in (0 : ℝ)..1, s * W s.toNNReal ω) =
          ∫ s in (0 : ℝ)..1, ((6 * i.1.1 - 4) + (6 - 12 * i.1.1) * s) * W s.toNNReal ω := by
        let a₀ : ℝ := 6 * i.1.1 - 4
        let a₁ : ℝ := 6 - 12 * i.1.1
        have hi0 : IntervalIntegrable (fun s : ℝ ↦ a₀ * W s.toNNReal ω) volume 0 1 :=
          (continuous_const.mul hcw).intervalIntegrable 0 1
        have hi1 : IntervalIntegrable (fun s : ℝ ↦ a₁ * (s * W s.toNNReal ω)) volume 0 1 :=
          (continuous_const.mul (continuous_id.mul hcw)).intervalIntegrable 0 1
        have hlin : (fun s : ℝ ↦ (a₀ + a₁ * s) * W s.toNNReal ω) =
            fun s ↦ a₀ * W s.toNNReal ω + a₁ * (s * W s.toNNReal ω) := by funext s; ring
        have hsum_int : (∫ s in (0 : ℝ)..1, a₀ * W s.toNNReal ω) +
            ∫ s in (0 : ℝ)..1, a₁ * (s * W s.toNNReal ω) =
            ∫ s in (0 : ℝ)..1, (a₀ * W s.toNNReal ω + a₁ * (s * W s.toNNReal ω)) :=
          (intervalIntegral.integral_add hi0 hi1).symm
        change a₀ * (∫ s in (0 : ℝ)..1, W s.toNNReal ω) +
          a₁ * (∫ s in (0 : ℝ)..1, s * W s.toNNReal ω) = _
        rw [← intervalIntegral.integral_const_mul a₀ (fun s ↦ W s.toNNReal ω),
          ← intervalIntegral.integral_const_mul a₁ (fun s ↦ s * W s.toNNReal ω),
          hsum_int, ← hlin]
      simp only [X_I, Finset.restrict_def, unitDetrendedWiener_apply, detrendedWiener_apply,
        ht_eq, add_assoc, hint_eq]
      refine tendsto_const_nhds.add ?_
      have hc :
          Continuous (fun s : ℝ ↦ ((6 * i.1.1 - 4) + (6 - 12 * i.1.1) * s) * W s.toNNReal ω) :=
        (continuous_const.add (continuous_const.mul continuous_id)).mul hcw
      simpa only [wτ, smul_eq_mul, mul_assoc] using tendsto_unitLeftRiemannSum_normed hc
    refine ⟨0, (‖Z_L2‖ ^ 2).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_I_aemeas]
    exact map_eq_gaussianReal_of_tendsto_ae (sq_nonneg _) hG_seq hmean_seq
      (by simp_rw [hvar_seq]; exact (hlim_L2.norm).pow 2) htend_ae

private lemma processL2_unitDetrendedWiener_eq (hW : IsBrownianReal W P) (t : Set.Icc (0 : ℝ) 1) :
    processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW) t =
      hW.toIsPreBrownianReal.toL2 (iccToNNReal t) +
        (6 * t.1 - 4) • (∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal) +
        (6 - 12 * t.1) • (∫ u in (0 : ℝ)..1, u • hW.toIsPreBrownianReal.toL2 u.toNNReal) :=
  Lp.ext_iff.mpr <|
    (coeFn_processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW) t).trans
    (unitDetrendedWiener_ae_eq_L2 hW t)

/-- Zero mean of `unitDetrendedWiener W` under `IsBrownianReal W P`. -/
theorem IsBrownianReal.integral_unitDetrendedWiener (hW : IsBrownianReal W P)
    (t : Set.Icc (0 : ℝ) 1) :
    ∫ ω, unitDetrendedWiener W t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  let oneL2 : Lp ℝ 2 P := h1.toLp (fun _ ↦ (1 : ℝ))
  have hinner_eq (v : Lp ℝ 2 P) : ⟪oneL2, v⟫_ℝ = ∫ ω, v ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with ω hω
    simp only [oneL2, RCLike.inner_apply, conj_trivial, hω, mul_one]
  rw [← integral_congr_ae (coeFn_processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
    t),
    ← hinner_eq, processL2_unitDetrendedWiener_eq hW t, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right]
  have hWt : ⟪oneL2, hW.toIsPreBrownianReal.toL2 (iccToNNReal t)⟫_ℝ = 0 := by
    rw [hinner_eq, integral_congr_ae (hW.toIsPreBrownianReal.coeFn_toL2 (iccToNNReal t)),
      hW.toIsPreBrownianReal.integral_eval]
  have hI (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
      ⟪oneL2, ∫ u in (0 : ℝ)..1, ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = 0 := by
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal) volume 0 1 :=
      (hψ.smul hW.toIsPreBrownianReal.continuous_toL2_toNNReal).intervalIntegrable 0 1
    change
      (innerSL ℝ oneL2) (∫ u in (0 : ℝ)..1, ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal) = 0
    rw [← (innerSL ℝ oneL2).intervalIntegral_comp_comm hint]
    have hz (u : ℝ) : (innerSL ℝ oneL2) (ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal) = 0 := by
      change ⟪oneL2, ψ u • hW.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = 0
      rw [inner_smul_right, hinner_eq,
        integral_congr_ae (hW.toIsPreBrownianReal.coeFn_toL2 u.toNNReal),
        hW.toIsPreBrownianReal.integral_eval, mul_zero]
    simp [hz]
  have hI0 := hI (fun _ ↦ 1) continuous_const
  simp only [one_smul] at hI0
  have hI1 := hI id continuous_id
  simp only [id_eq] at hI1
  rw [hWt, hI0, hI1]; simp

/-- Quadratic-mean continuity of `unitDetrendedWiener W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsBrownianReal.continuous_processL2_unitDetrendedWiener (hW : IsBrownianReal W P) :
    Continuous (processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)) := by
  have heq : processL2 (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ hW.toIsPreBrownianReal.toL2 (iccToNNReal t) +
        (6 * t.1 - 4) • (∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal) +
        (6 - 12 * t.1) • (∫ u in (0 : ℝ)..1, u • hW.toIsPreBrownianReal.toL2 u.toNNReal) :=
    funext (processL2_unitDetrendedWiener_eq hW)
  rw [heq]
  refine ((hW.toIsPreBrownianReal.continuous_toL2.comp
    (Continuous.subtype_mk continuous_subtype_val _)).add ?_).add ?_
  · exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).smul
      continuous_const
  · exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul
      continuous_const

/-- **Covariance kernel of `unitDetrendedWiener W`**: `processCovKernel` equals
`detrendedWienerKernelMap`. -/
theorem IsBrownianReal.processCovKernel_unitDetrendedWiener (hW : IsBrownianReal W P) :
    processCovKernel (IsBrownianReal.isGaussianProcess_unitDetrendedWiener hW)
      (IsBrownianReal.continuous_processL2_unitDetrendedWiener hW) = detrendedWienerKernelMap := by
  ext ⟨s, t⟩
  let Ws := hW.toIsPreBrownianReal.toL2 (iccToNNReal s)
  let Wt := hW.toIsPreBrownianReal.toL2 (iccToNNReal t)
  let I₀ : Lp ℝ 2 P := ∫ u in (0 : ℝ)..1, hW.toIsPreBrownianReal.toL2 u.toNNReal
  let I₁ : Lp ℝ 2 P := ∫ u in (0 : ℝ)..1, u • hW.toIsPreBrownianReal.toL2 u.toNNReal
  have hs0 : ⟪Ws, I₀⟫_ℝ = s.1 - s.1 ^ 2 / 2 := by
    have h := inner_toL2_intervalIntegral_smul hW.toIsPreBrownianReal
      (ψ := fun _ ↦ (1 : ℝ)) continuous_const s
    simp only [one_smul, one_mul] at h; exact h.trans (integral_min_unit s.2)
  have ht0 : ⟪I₀, Wt⟫_ℝ = t.1 - t.1 ^ 2 / 2 := by
    rw [real_inner_comm]
    have h := inner_toL2_intervalIntegral_smul hW.toIsPreBrownianReal
      (ψ := fun _ ↦ (1 : ℝ)) continuous_const t
    simp only [one_smul, one_mul] at h; exact h.trans (integral_min_unit t.2)
  have hs1 : ⟪Ws, I₁⟫_ℝ = s.1 / 2 - s.1 ^ 3 / 6 := by
    have h := inner_toL2_intervalIntegral_smul hW.toIsPreBrownianReal (ψ := id) continuous_id s
    simp only [id_eq] at h; exact h.trans (integral_mul_min_unit s.2)
  have ht1 : ⟪I₁, Wt⟫_ℝ = t.1 / 2 - t.1 ^ 3 / 6 := by
    rw [real_inner_comm]
    have h := inner_toL2_intervalIntegral_smul hW.toIsPreBrownianReal (ψ := id) continuous_id t
    simp only [id_eq] at h; exact h.trans (integral_mul_min_unit t.2)
  have h00 : ⟪I₀, I₀⟫_ℝ = 1 / 3 := inner_I0_I0 hW.toIsPreBrownianReal
  have h01 : ⟪I₀, I₁⟫_ℝ = 5 / 24 := inner_I0_I1 hW.toIsPreBrownianReal
  have h10 : ⟪I₁, I₀⟫_ℝ = 5 / 24 := by rw [real_inner_comm, h01]
  have h11 : ⟪I₁, I₁⟫_ℝ = 2 / 15 := inner_I1_I1 hW.toIsPreBrownianReal
  have hst : ⟪Ws, Wt⟫_ℝ = min s.1 t.1 := by
    change ⟪hW.toIsPreBrownianReal.toL2 (iccToNNReal s),
      hW.toIsPreBrownianReal.toL2 (iccToNNReal t)⟫_ℝ = min s.1 t.1
    rw [hW.toIsPreBrownianReal.inner_toL2 (iccToNNReal s) (iccToNNReal t), NNReal.coe_min,
      coe_iccToNNReal, coe_iccToNNReal]
  rw [processCovKernel_apply, processL2_unitDetrendedWiener_eq hW s,
    processL2_unitDetrendedWiener_eq hW t]
  change ⟪Ws + (6 * s.1 - 4) • I₀ + (6 - 12 * s.1) • I₁,
    Wt + (6 * t.1 - 4) • I₀ + (6 - 12 * t.1) • I₁⟫_ℝ = _
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hst, hs0, ht0, hs1, ht1, h00, h01, h10, h11,
    detrendedWienerKernelMap_apply, detrendedWienerKernel_apply]
  ring

/-- Almost-sure sample-path continuity of `unitDetrendedWiener W` on `Set.Icc (0 : ℝ) 1`. -/
theorem IsBrownianReal.ae_continuous_unitDetrendedWiener (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ unitDetrendedWiener W t ω) := by
  filter_upwards [hW.cont] with ω hcont
  have hW' : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ W t.1.toNNReal ω) :=
    (hcont.comp continuous_real_toNNReal).comp continuous_subtype_val
  have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      (6 * t.1 - 4) * (∫ s in (0 : ℝ)..1, W s.toNNReal ω)) :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const
  have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      (6 - 12 * t.1) * (∫ s in (0 : ℝ)..1, s * W s.toNNReal ω)) :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const
  exact (hW'.add h1).add h2

end StochasticProcesses

/-! ### Unconditional positive semidefiniteness and concrete Wiener-space witness -/

section Witness

/-- Every finite evaluation matrix of `wienerKernelMap` on `[0, 1]` is positive semidefinite. -/
theorem posSemidef_wienerKernelMap (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun a b ↦ wienerKernelMap (x a, x b)).PosSemidef := by
  rw [← (IsPreBrownianReal.processCovKernel_unitWiener isPreBrownianReal_gluedWienerProcess)]
  exact posSemidef_processCovKernel _ _ n x

/-- Every finite evaluation matrix of `demeanedWienerKernelMap` on `[0, 1]` is positive
semidefinite. -/
theorem posSemidef_demeanedWienerKernelMap (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun a b ↦ demeanedWienerKernelMap (x a, x b)).PosSemidef := by
  rw [← (IsBrownianReal.processCovKernel_unitDemeanedWiener isBrownianReal_gluedWienerProcess)]
  exact posSemidef_processCovKernel _ _ n x

/-- Every finite evaluation matrix of `detrendedWienerKernelMap` on `[0, 1]` is positive
semidefinite. -/
theorem posSemidef_detrendedWienerKernelMap (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun a b ↦ detrendedWienerKernelMap (x a, x b)).PosSemidef := by
  rw [← (IsBrownianReal.processCovKernel_unitDetrendedWiener isBrownianReal_gluedWienerProcess)]
  exact posSemidef_processCovKernel _ _ n x

/-- Every finite evaluation matrix of `bridgeKernelMap` on `[0, 1]` is positive semidefinite. -/
theorem posSemidef_bridgeKernelMap (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun a b ↦ bridgeKernelMap (x a, x b)).PosSemidef := by
  rw [← (IsPreBrownianReal.processCovKernel_unitBrownianBridge
    isPreBrownianReal_gluedWienerProcess)]
  exact posSemidef_processCovKernel _ _ n x

/-- **Domain-authentic Wiener-space witness**: on `stdWienerInfinitePi` with `gluedWienerProcess`,
all four processes (`unitWiener`, `unitDemeanedWiener`, `unitDetrendedWiener`, and
`unitBrownianBridge`) are centered quadratic-mean continuous Gaussian processes on `[0, 1]` whose
covariance kernels equal `wienerKernelMap`, `demeanedWienerKernelMap`, `detrendedWienerKernelMap`,
and `bridgeKernelMap`, and `demeanedWiener` / `detrendedWiener` satisfy their exact pathwise
integral-orthogonality identities for every sample path. -/
theorem exists_wiener_karhunenLoeve_processes_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsGaussianProcess (unitWiener gluedWienerProcess) stdWienerInfinitePi ∧
      IsGaussianProcess (unitDemeanedWiener gluedWienerProcess) stdWienerInfinitePi ∧
      IsGaussianProcess (unitDetrendedWiener gluedWienerProcess) stdWienerInfinitePi ∧
      IsGaussianProcess (unitBrownianBridge gluedWienerProcess) stdWienerInfinitePi ∧
      processCovKernel
        (IsPreBrownianReal.isGaussianProcess_unitWiener isPreBrownianReal_gluedWienerProcess)
        (IsPreBrownianReal.continuous_processL2_unitWiener isPreBrownianReal_gluedWienerProcess) =
          wienerKernelMap ∧
      processCovKernel
        (IsBrownianReal.isGaussianProcess_unitDemeanedWiener isBrownianReal_gluedWienerProcess)
        (IsBrownianReal.continuous_processL2_unitDemeanedWiener isBrownianReal_gluedWienerProcess) =
        demeanedWienerKernelMap ∧
      processCovKernel
        (IsBrownianReal.isGaussianProcess_unitDetrendedWiener isBrownianReal_gluedWienerProcess)
        (IsBrownianReal.continuous_processL2_unitDetrendedWiener isBrownianReal_gluedWienerProcess)
          =
        detrendedWienerKernelMap ∧
      processCovKernel
        (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge
          isPreBrownianReal_gluedWienerProcess)
        (IsPreBrownianReal.continuous_processL2_unitBrownianBridge
          isPreBrownianReal_gluedWienerProcess) =
        bridgeKernelMap ∧
      (∀ ω, ∫ t in (0 : ℝ)..1, demeanedWiener gluedWienerProcess t ω = 0) ∧
      (∀ ω, ∫ t in (0 : ℝ)..1, detrendedWiener gluedWienerProcess t ω = 0) ∧
      (∀ ω, ∫ t in (0 : ℝ)..1, t * detrendedWiener gluedWienerProcess t ω = 0) :=
  ⟨inferInstance,
    (IsPreBrownianReal.isGaussianProcess_unitWiener isPreBrownianReal_gluedWienerProcess),
    (IsBrownianReal.isGaussianProcess_unitDemeanedWiener isBrownianReal_gluedWienerProcess),
    (IsBrownianReal.isGaussianProcess_unitDetrendedWiener isBrownianReal_gluedWienerProcess),
    (IsPreBrownianReal.isGaussianProcess_unitBrownianBridge isPreBrownianReal_gluedWienerProcess),
    (IsPreBrownianReal.processCovKernel_unitWiener isPreBrownianReal_gluedWienerProcess),
    (IsBrownianReal.processCovKernel_unitDemeanedWiener isBrownianReal_gluedWienerProcess),
    (IsBrownianReal.processCovKernel_unitDetrendedWiener isBrownianReal_gluedWienerProcess),
    (IsPreBrownianReal.processCovKernel_unitBrownianBridge isPreBrownianReal_gluedWienerProcess),
    fun ω ↦ integral_demeanedWiener_eq_zero (continuous_gluedWienerProcess ω),
    fun ω ↦ integral_detrendedWiener_eq_zero (continuous_gluedWienerProcess ω),
    fun ω ↦ integral_mul_detrendedWiener_eq_zero (continuous_gluedWienerProcess ω)⟩

end Witness

end Papers.arxiv_2103_13249
