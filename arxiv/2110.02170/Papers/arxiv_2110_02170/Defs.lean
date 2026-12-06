module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, Aamir Hamid Dar,
   "Uncertainty Principles for Quaternion Linear Canonical S Transform", arXiv:2110.02170 (v1),
   https://arxiv.org/abs/2110.02170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided
public import Papers.arxiv_2110_02170.LCT1D

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Two-Dimensional Q-LCST Definitions, Bounds, Inversion, and Window Energy

This module formalizes Sections 2.3 and 3.1 (together with equation (3.16)) of Bhat and Dar,
*Uncertainty Principles for Quaternion Linear Canonical S-Transform* (`arXiv:2110.02170v1`),
and publicly re-exports `Papers.arxiv_2110_02170.LCT1D` (Sections 2.1–2.2). It covers the
2D quaternion linear canonical S-transform (`qLCST`), its `L² × L² → L^∞` Cauchy–Schwarz bound,
joint continuity on `ℝ² × ℝ²` for `L²` signals and windows, inversion via `twoSidedQLCTInv`,
canonical `SL(2, ℝ)` specializations (fractional rotation, Fresnel transvection, and Stockwell
transforms), window `L²` energy (`windowEnergy`), and compiling counterexamples for the transposed
inverse QLCT kernel in equation (2.7) and the `w`-dependent inverse Q-LCST formula in equation
(3.5).

## Main declarations

* `Papers.arxiv_2110_02170.qLCST`, `Papers.arxiv_2110_02170.qLCST_def`,
  `Papers.arxiv_2110_02170.qLCST_eq_twoSidedQLCT`, `Papers.arxiv_2110_02170.qLCST_add`,
  `Papers.arxiv_2110_02170.qLCST_smul`, `Papers.arxiv_2110_02170.qLCST_congr_ae`: 2D Q-LCST
  definition, QLCT factorization, linearity, and a.e. invariance.
* `Papers.arxiv_2110_02170.integrable_mul_star_sub_of_memLp`,
  `Papers.arxiv_2110_02170.norm_qLCST_le_of_memLp`,
  `Papers.arxiv_2110_02170.continuous_qLCST_of_memLp`: `L²` windowed-product integrability,
  `L^∞` Cauchy–Schwarz bound, and joint continuity on `ℝ² × ℝ²`.
* `Papers.arxiv_2110_02170.twoSidedQLCTInv_qLCST_ae`,
  `Papers.arxiv_2110_02170.twoSidedQLCTInv_qLCST_of_continuous`: almost-everywhere and pointwise
  Q-LCST inversion via `twoSidedQLCTInv`.
* `Papers.arxiv_2110_02170.rotation_zero_one_ne_zero`,
  `Papers.arxiv_2110_02170.qLCST_rotation_eq`,
  `Papers.arxiv_2110_02170.qLCST_transvection_eq`,
  `Papers.arxiv_2110_02170.qLCST_fourierMatrix_eq`: fractional rotation, Fresnel transvection,
  and quaternion S-transform specializations.
* `Papers.arxiv_2110_02170.windowEnergy`, `Papers.arxiv_2110_02170.windowEnergy_def`,
  `Papers.arxiv_2110_02170.windowEnergy_nonneg`, `Papers.arxiv_2110_02170.windowEnergy_pos`:
  `L²` window energy `Λ_ψ = ∫ u, ‖ψ u‖ ^ 2` (eq. (3.16)).
* `Papers.arxiv_2110_02170.twoSidedQLCTInv_literal_ne_example`,
  `Papers.arxiv_2110_02170.qLCST_inv_w_dep_ne_example`: Schwartz/Gaussian counterexamples to
  the transposed inverse QLCT kernel in eq. (2.7) and the `w`-dependent window in eq. (3.5).

## Source correspondence

Corresponds to `main.tex`, Sections 2.3, 3.1, and eq. (3.16):
* Section 2.3, eqs. (2.6)–(2.8): `Quaternion.twoSidedQLCT`, `Quaternion.twoSidedQLCTInv`,
  `Quaternion.lctKernel`, `twoSidedQLCTInv_literal_ne_example`.
* Section 3.1, Definition 3.1 and eqs. (3.2)–(3.3): `qLCST`, `qLCST_def`.
* Section 3.1, special transforms (fractional, Fresnel, Stockwell):
  `rotation_zero_one_ne_zero`, `qLCST_rotation_eq`, `qLCST_transvection_eq`,
  `qLCST_fourierMatrix_eq`.
* Section 3.1, eq. (3.4): `qLCST_eq_twoSidedQLCT`.
* Section 3.1, eq. (3.5): `twoSidedQLCTInv_qLCST_ae`, `twoSidedQLCTInv_qLCST_of_continuous`,
  `qLCST_inv_w_dep_ne_example`.
* Section 3.3, eq. (3.16): `windowEnergy`, `windowEnergy_def`, `windowEnergy_nonneg`,
  `windowEnergy_pos`.

## Formalization Notes

* Transposed inverse QLCT kernel arguments in eq. (2.7): `main.tex`
  (Section 2.3, line 153) writes `K_{M_1}^{-\mu_1}(u_1, x_1)` and `K_{M_2}^{-\mu_2}(u_2, x_2)`
  with transposed arguments `(u_s, x_s)` instead of `(x_s, u_s)`, which holds only when
  `A_s = D_s`. `Quaternion.twoSidedQLCTInv` uses `(x_s, u_s)`, and
  `twoSidedQLCTInv_literal_ne_example` refutes the transposed order for
  `M₁ = M₂ = Matrix.of (2, 1; 1, 1)`.
* Kernel exponent in eq. (3.3): `main.tex` (Section 3.1, eq. (3.3))
  writes `-\pi / 2` inside the exponent `e^{\mu_s(\dots - \pi / 2)}`, which is a typographical
  discrepancy compared to eq. (2.3) (which has an overall factor `1/2`), eq. (2.8), and all
  subsequent Section 3.2 proofs, where `-\pi / 4` is used. `Quaternion.lctKernel` uses
  `- Real.pi / 4`.
* Window signature in Definition 3.1 vs. eq. (3.2): Definition 3.1 states
  `\Psi \in L^2(\mathbb{R}^2, \mathbb{H})` with
  `\int_{\mathbb{R}^2} \Psi(\mathbf{x})\,d\mathbf{x} = 1`,
  whereas eq. (3.2) evaluates `\overline{\Psi(\mathbf{u} - \mathbf{x}, \mathbf{w})}` as a
  function on `\mathbb{R}^2 \times \mathbb{R}^2` (and similarly eq. (2.4) in Section 2.2 evaluates
  `\overline{\psi(u - x, w)}`). Here `qLCST` uses the two-argument signature
  `Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ` matching (3.2), while
  `norm_qLCST_le_of_memLp`, `continuous_qLCST_of_memLp`, and the inversion theorems specialize to
  `w`-independent windows `fun t _ ↦ ψ t` with `MemLp ψ 2 volume`.
* Inversion formulas (2.5) and (3.5): both equations keep the frequency variable `w` inside
  `\overline{\psi(u - x, w)}` / `\overline{\Psi(u - x, w)}` on the left-hand side even though
  `w` is integrated out on the right-hand side; inversion holds for `w`-independent windows, while
  `qLCST_inv_w_dep_ne_example` refutes (3.5) for a `w`-dependent two-component Gaussian window
  satisfying `∫ t, Ψ t w₀ = 1` for every `w₀`.
* Kernel square-root normalization in (2.3), (2.8), (3.3): `main.tex` writes `\sqrt{2\pi B_s}`
  without absolute value; `Quaternion.lctKernel` uses `|M 0 1|` so the normalization remains
  real-valued for negative `M 0 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02170

open Quaternion MeasureTheory Filter
open scoped Quaternion Topology SchwartzMap

/-! ### 1. Two-dimensional Q-LCST definition, bounds, continuity, and inversion (Section 3.1) -/

/-- The two-dimensional quaternion linear canonical S-transform (Q-LCST) of `f : ℝ² → ℍ`
with respect to a two-argument window `Ψ : ℝ² → ℝ² → ℍ` and unimodular parameter matrices
`M₁, M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ` (`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`). -/
def qLCST (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * star (Ψ (u - x) w) *
      lctKernel M₂ h₂ quatJ (x 1) (w 1)

/-- Definitional expansion of `qLCST`. -/
theorem qLCST_def (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w = ∫ x : EuclideanSpace ℝ (Fin 2),
      lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * star (Ψ (u - x) w) *
        lctKernel M₂ h₂ quatJ (x 1) (w 1) := (rfl)

/-- Factorization of the two-dimensional Q-LCST as the two-sided QLCT of the windowed product
`x ↦ f x * star (Ψ (u - x) w)`. -/
theorem qLCST_eq_twoSidedQLCT (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w =
      twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (Ψ (u - x) w)) w := by
  rw [qLCST_def, twoSidedQLCT_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_assoc]

/-- Additivity of `qLCST` when the two windowed products are integrable. -/
theorem qLCST_add (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} {u w : EuclideanSpace ℝ (Fin 2)}
    (hf : Integrable (fun x ↦ f x * star (Ψ (u - x) w)) volume)
    (hg : Integrable (fun x ↦ g x * star (Ψ (u - x) w)) volume) :
    qLCST Ψ M₁ M₂ h₁ h₂ (f + g) u w =
      qLCST Ψ M₁ M₂ h₁ h₂ f u w + qLCST Ψ M₁ M₂ h₁ h₂ g u w := by
  rw [qLCST_eq_twoSidedQLCT, qLCST_eq_twoSidedQLCT, qLCST_eq_twoSidedQLCT,
    ← twoSidedQLCT_add M₁ M₂ h₁ h₂ hf hg w]
  congr 1; funext x; simp [add_mul]

/-- Real scalar homogeneity of `qLCST`. -/
theorem qLCST_smul (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ M₁ M₂ h₁ h₂ (c • f) u w = c • qLCST Ψ M₁ M₂ h₁ h₂ f u w := by
  rw [qLCST_eq_twoSidedQLCT, qLCST_eq_twoSidedQLCT, ← twoSidedQLCT_smul M₁ M₂ h₁ h₂ c _ w]
  congr 1; funext x; simp

/-- Almost-everywhere equal signals have the same two-dimensional Q-LCST. -/
theorem qLCST_congr_ae (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (h : f =ᵐ[volume] g)
    (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w = qLCST Ψ M₁ M₂ h₁ h₂ g u w := by
  rw [qLCST_def, qLCST_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Integrability of the windowed product `x ↦ f x * star (ψ (u - x))` for `f, ψ ∈ L²(ℝ², ℍ)`. -/
theorem integrable_mul_star_sub_of_memLp {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (u : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ f x * star (ψ (u - x))) volume := by
  have hψ_sub : MemLp (fun x ↦ ψ (u - x)) 2 volume :=
    hψ.comp_measurePreserving (Measure.measurePreserving_sub_left volume u)
  refine ((hf.integrable_norm_pow two_ne_zero).add
    (hψ_sub.integrable_norm_pow two_ne_zero)).mono'
    (hf.aestronglyMeasurable.mul hψ_sub.aestronglyMeasurable.star)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Quaternion.norm_star]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖ψ (u - x)‖), sq_nonneg ‖f x‖, sq_nonneg ‖ψ (u - x)‖]

/-- `L² × L² → L^∞` Cauchy–Schwarz bound for the Q-LCST with a `w`-independent window `ψ`. -/
theorem norm_qLCST_le_of_memLp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (u w : EuclideanSpace ℝ (Fin 2)) :
    ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ≤
      1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) *
        (Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖ψ x‖ ^ 2)) := by
  have hψ_sub : MemLp (fun x ↦ ψ (u - x)) 2 volume :=
    hψ.comp_measurePreserving (Measure.measurePreserving_sub_left volume u)
  have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf_r : MemLp f (ENNReal.ofReal 2) volume := by rw [hof2]; exact hf
  have hψ_r : MemLp (fun x ↦ ψ (u - x)) (ENNReal.ofReal 2) volume := by rw [hof2]; exact hψ_sub
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf_r hψ_r
  have hsub_eq : ∫ x : EuclideanSpace ℝ (Fin 2), ‖ψ (u - x)‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖ψ x‖ ^ 2 :=
    integral_sub_left_eq_self (fun x ↦ ‖ψ x‖ ^ 2) volume u
  have hnorm_eq : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x * star (ψ (u - x))‖) =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ * ‖ψ (u - x)‖ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_mul, Quaternion.norm_star])
  have hcs' : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x * star (ψ (u - x))‖ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖ψ x‖ ^ 2) := by
    rw [hnorm_eq]
    refine hcs.trans_eq ?_
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
      integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖ψ (u - x)‖),
      hsub_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [qLCST_eq_twoSidedQLCT]
  exact (norm_twoSidedQLCT_le M₁ M₂ h₁ h₂ _ w).trans
    (mul_le_mul_of_nonneg_left hcs' (by positivity))

private lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma tendsto_integral_norm_compact_translate_sub_sq
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) :
    Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖g (z + y) - g y‖ ^ 2) (𝓝 0) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := (hg_supp.isCompact_range hg_cont).isBounded.subset_closedBall 0
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (R + 1)
  have hK_lt : volume K ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1)).measure_lt_top.ne
  have hK_int : Integrable (K.indicator (fun _ ↦ (2 * M) ^ 2)) volume :=
    (integrableOn_const (by simp [hK_lt])).integrable_indicator measurableSet_closedBall
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (ι := EuclideanSpace ℝ (Fin 2)) (l := 𝓝 0) (f := fun _ ↦ (0 : ℝ))
    (F := fun z y ↦ ‖g (z + y) - g y‖ ^ 2) (K.indicator (fun _ ↦ (2 * M) ^ 2))
    (Eventually.of_forall fun z ↦
      (((hg_cont.comp (continuous_const.add continuous_id)).sub
        hg_cont).norm.pow 2).aestronglyMeasurable)
    ?_ hK_int (Eventually.of_forall fun y ↦ ?_)
  · simpa using ht
  · filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with z hz
    refine Eventually.of_forall fun y ↦ ?_
    rw [mem_closedBall_zero_iff] at hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      have hgz : ‖g (z + y)‖ ≤ M := by
        simpa [mem_closedBall_zero_iff] using hM ⟨z + y, rfl⟩
      have hgy : ‖g y‖ ≤ M := by
        simpa [mem_closedBall_zero_iff] using hM ⟨y, rfl⟩
      have htr : ‖g (z + y) - g y‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
      exact sq_le_sq' (by linarith [norm_nonneg (g (z + y) - g y)]) htr
    · rw [Set.indicator_of_notMem hy]
      have hy_gt : R + 1 < ‖y‖ := by
        simpa [K, mem_closedBall_zero_iff, not_le] using hy
      have hgy0 : g y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have h1 := hR hmem; rw [mem_closedBall_zero_iff] at h1; linarith
      have hgz0 : g (z + y) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have h1 := hR hmem; rw [mem_closedBall_zero_iff] at h1
        have h2 : ‖y‖ ≤ ‖z + y‖ + ‖z‖ := by
          simpa [add_sub_cancel_left, norm_neg] using norm_add_le (z + y) (-z)
        linarith
      simp [hgz0, hgy0]
  · have hcont_z : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z + y)) 0 :=
      hg_cont.continuousAt.comp (continuousAt_id.add continuousAt_const)
    have hcont_norm : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖g (z + y) - g y‖ ^ 2) 0 :=
      ((hcont_z.sub continuousAt_const).norm).pow 2
    simpa using hcont_norm.tendsto

private lemma tendsto_integral_norm_translate_sub_sq
    {ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hψ : MemLp ψ 2 volume) :
    Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖ψ (z + y) - ψ y‖ ^ 2) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hψ' : MemLp ψ (ENNReal.ofReal 2) volume := by rw [hof2]; exact hψ
  obtain ⟨g, hg_supp, hg_err, hg_cont, _⟩ :=
    hψ'.exists_hasCompactSupport_integral_rpow_sub_le zero_lt_two (by positivity : 0 < ε / 10)
  have hg_err' : (∫ y : EuclideanSpace ℝ (Fin 2), ‖ψ y - g y‖ ^ 2) ≤ ε / 10 := by
    simpa only [Real.rpow_two] using hg_err
  have hg_mem2 : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hdiff_mem : MemLp (fun y ↦ ψ y - g y) 2 volume := hψ.sub hg_mem2
  have hdiff_int : Integrable (fun y ↦ ‖ψ y - g y‖ ^ 2) volume :=
    hdiff_mem.integrable_norm_pow two_ne_zero
  have hlim := tendsto_integral_norm_compact_translate_sub_sq hg_supp hg_cont
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 10) (by positivity)] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hz ⊢
  have h1_mem : MemLp (fun y ↦ ψ (z + y) - g (z + y)) 2 volume :=
    hdiff_mem.comp_measurePreserving (measurePreserving_add_left volume z)
  have h1_int : Integrable (fun y ↦ ‖ψ (z + y) - g (z + y)‖ ^ 2) volume :=
    h1_mem.integrable_norm_pow two_ne_zero
  have h2_int : Integrable (fun y ↦ ‖g (z + y) - g y‖ ^ 2) volume :=
    ((hg_mem2.comp_measurePreserving (measurePreserving_add_left volume z)).sub
      hg_mem2).integrable_norm_pow two_ne_zero
  have hz_mem : MemLp (fun y ↦ ψ (z + y) - ψ y) 2 volume :=
    (hψ.comp_measurePreserving (measurePreserving_add_left volume z)).sub hψ
  have hz_int : Integrable (fun y ↦ ‖ψ (z + y) - ψ y‖ ^ 2) volume :=
    hz_mem.integrable_norm_pow two_ne_zero
  have hpt : ∀ y, ‖ψ (z + y) - ψ y‖ ^ 2 ≤
      3 * ‖ψ (z + y) - g (z + y)‖ ^ 2 + 3 * ‖g (z + y) - g y‖ ^ 2 + 3 * ‖ψ y - g y‖ ^ 2 := by
    intro y
    have hsplit :
        ψ (z + y) - ψ y = (ψ (z + y) - g (z + y)) + (g (z + y) - g y) - (ψ y - g y) := by
      abel
    have htri : ‖ψ (z + y) - ψ y‖ ≤
        ‖ψ (z + y) - g (z + y)‖ + ‖g (z + y) - g y‖ + ‖ψ y - g y‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have hsq : ‖ψ (z + y) - ψ y‖ ^ 2 ≤
        (‖ψ (z + y) - g (z + y)‖ + ‖g (z + y) - g y‖ + ‖ψ y - g y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine hsq.trans ((sq_add_three_le _ _ _).trans_eq ?_)
    ring
  have hsum1 :
      ∫ y : EuclideanSpace ℝ (Fin 2),
        3 * ‖ψ (z + y) - g (z + y)‖ ^ 2 + 3 * ‖g (z + y) - g y‖ ^ 2 + 3 * ‖ψ y - g y‖ ^ 2 =
        (∫ y, 3 * ‖ψ (z + y) - g (z + y)‖ ^ 2 + 3 * ‖g (z + y) - g y‖ ^ 2) +
          ∫ y, 3 * ‖ψ y - g y‖ ^ 2 :=
    integral_add ((h1_int.const_mul 3).add (h2_int.const_mul 3)) (hdiff_int.const_mul 3)
  have hsum2 :
      ∫ y : EuclideanSpace ℝ (Fin 2),
        3 * ‖ψ (z + y) - g (z + y)‖ ^ 2 + 3 * ‖g (z + y) - g y‖ ^ 2 =
        (∫ y, 3 * ‖ψ (z + y) - g (z + y)‖ ^ 2) + ∫ y, 3 * ‖g (z + y) - g y‖ ^ 2 :=
    integral_add (h1_int.const_mul 3) (h2_int.const_mul 3)
  have hmono : ∫ y, ‖ψ (z + y) - ψ y‖ ^ 2 ≤
      3 * (∫ y, ‖ψ (z + y) - g (z + y)‖ ^ 2) + 3 * (∫ y, ‖g (z + y) - g y‖ ^ 2) +
        3 * (∫ y, ‖ψ y - g y‖ ^ 2) := by
    refine (integral_mono hz_int
      (((h1_int.const_mul 3).add (h2_int.const_mul 3)).add (hdiff_int.const_mul 3))
      hpt).trans_eq ?_
    change ∫ y, 3 * ‖ψ (z + y) - g (z + y)‖ ^ 2 + 3 * ‖g (z + y) - g y‖ ^ 2 +
        3 * ‖ψ y - g y‖ ^ 2 = _
    rw [hsum1, hsum2, integral_const_mul, integral_const_mul, integral_const_mul]
  have htrans : ∫ y, ‖ψ (z + y) - g (z + y)‖ ^ 2 = ∫ y, ‖ψ y - g y‖ ^ 2 :=
    integral_add_left_eq_self (fun y ↦ ‖ψ y - g y‖ ^ 2) z
  calc ∫ y, ‖ψ (z + y) - ψ y‖ ^ 2
      ≤ 3 * (∫ y, ‖ψ (z + y) - g (z + y)‖ ^ 2) + 3 * (∫ y, ‖g (z + y) - g y‖ ^ 2) +
          3 * (∫ y, ‖ψ y - g y‖ ^ 2) := hmono
    _ = 3 * (∫ y, ‖ψ y - g y‖ ^ 2) + 3 * (∫ y, ‖g (z + y) - g y‖ ^ 2) +
          3 * (∫ y, ‖ψ y - g y‖ ^ 2) := by rw [htrans]
    _ < 3 * (ε / 10) + 3 * (ε / 10) + 3 * (ε / 10) := by linarith
    _ < ε := by linarith

/-- Joint continuity on `ℝ² × ℝ²` of the two-dimensional Q-LCST for any `L²` signal `f` and
`w`-independent `L²` window `ψ`. -/
theorem continuous_qLCST_of_memLp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, w₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) * Real.sqrt (∫ x, ‖f x‖ ^ 2)
  let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    C * Real.sqrt (∫ y, ‖ψ ((p.1 - u₀) + y) - ψ y‖ ^ 2) +
      ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ p.2 -
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w₀‖
  have hbound : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2 -
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w₀‖ ≤ φ p := by
    intro ⟨u, w⟩
    have hi1 := integrable_mul_star_sub_of_memLp hf hψ u
    have hi2 := integrable_mul_star_sub_of_memLp hf hψ u₀
    let ψ' : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦ ψ ((u - u₀) + t) - ψ t
    have hψ' : MemLp ψ' 2 volume :=
      (hψ.comp_measurePreserving (measurePreserving_add_left volume (u - u₀))).sub hψ
    have hdiff : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w -
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w =
        qLCST (fun t _ ↦ ψ' t) M₁ M₂ h₁ h₂ f u₀ w := by
      rw [qLCST_eq_twoSidedQLCT, qLCST_eq_twoSidedQLCT, qLCST_eq_twoSidedQLCT,
        sub_eq_add_neg,
        ← neg_one_smul ℝ (twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u₀ - x))) w),
        ← twoSidedQLCT_smul M₁ M₂ h₁ h₂ (-1) _ w,
        ← twoSidedQLCT_add M₁ M₂ h₁ h₂ hi1 (hi2.smul (-1)) w]
      congr 1; funext x
      have hux : (u - u₀) + (u₀ - x) = u - x := sub_add_sub_cancel u u₀ x
      change f x * star (ψ (u - x)) + (-1 : ℝ) • (f x * star (ψ (u₀ - x))) =
        f x * star (ψ ((u - u₀) + (u₀ - x)) - ψ (u₀ - x))
      rw [hux, star_sub, mul_sub, neg_one_smul]
      exact (sub_eq_add_neg _ _).symm
    have hnorm1 : ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w -
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w‖ ≤
        C * Real.sqrt (∫ y, ‖ψ ((u - u₀) + y) - ψ y‖ ^ 2) := by
      rw [hdiff]
      refine (norm_qLCST_le_of_memLp M₁ M₂ h₁ h₂ hf hψ' u₀ w).trans_eq ?_
      dsimp only [C, ψ']; ring
    calc ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w -
          qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w₀‖
        = ‖(qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w -
              qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w) +
            (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w -
              qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w₀)‖ := by
          congr 1; abel
      _ ≤ ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w -
              qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w‖ +
            ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w -
              qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w₀‖ :=
          norm_add_le _ _
      _ ≤ φ (u, w) := by dsimp only [φ]; gcongr
  have hcont_snd : Continuous fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w := by
    rw [show (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w) =
        twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u₀ - x))) from
      funext fun w ↦ qLCST_eq_twoSidedQLCT _ M₁ M₂ h₁ h₂ f u₀ w]
    exact continuous_twoSidedQLCT M₁ M₂ h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u₀)
  have hlim1 : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      C * Real.sqrt (∫ y, ‖ψ ((p.1 - u₀) + y) - ψ y‖ ^ 2)) (𝓝 (u₀, w₀)) (𝓝 0) := by
    have hsub0 : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 - u₀)
        (𝓝 (u₀, w₀)) (𝓝 0) := by
      have hcont_sub : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          p.1 - u₀) := continuous_fst.sub continuous_const
      simpa [sub_self] using (hcont_sub.continuousAt (x := (u₀, w₀))).tendsto
    have hsq := (tendsto_integral_norm_translate_sub_sq hψ).comp hsub0
    have hrt : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt (∫ y, ‖ψ ((p.1 - u₀) + y) - ψ y‖ ^ 2)) (𝓝 (u₀, w₀)) (𝓝 0) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    simpa [mul_zero] using tendsto_const_nhds.mul hrt
  have hlim2 : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ p.2 -
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u₀ w₀‖)
      (𝓝 (u₀, w₀)) (𝓝 0) :=
    ((hcont_snd.comp continuous_snd).sub continuous_const).norm.continuousAt.tendsto.trans_eq
      (by simp)
  have hφ : Tendsto φ (𝓝 (u₀, w₀)) (𝓝 0) := by simpa [add_zero] using hlim1.add hlim2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hφ

/-- **Almost-everywhere inversion** of the Q-LCST for `w`-independent `L²` windows. -/
theorem twoSidedQLCTInv_qLCST_ae {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (u : EuclideanSpace ℝ (Fin 2))
    (hInt : Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) =ᵐ[volume]
      fun x ↦ f x * star (ψ (u - x)) := by
  have hq : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
      twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
    funext fun w ↦ qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w
  rw [hq] at hInt ⊢
  exact twoSidedQLCTInv_twoSidedQLCT_ae h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hInt

/-- **Pointwise inversion** of the Q-LCST for continuous `L²` signals and `w`-independent
continuous `L²` windows. -/
theorem twoSidedQLCTInv_qLCST_of_continuous {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_cont : Continuous f) (hψ_cont : Continuous ψ)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (u : EuclideanSpace ℝ (Fin 2))
    (hInt : Integrable (fun w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x =
      f x * star (ψ (u - x)) := by
  have hq : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
      twoSidedQLCT M₁ M₂ h₁ h₂ (fun y ↦ f y * star (ψ (u - y))) :=
    funext fun w ↦ qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w
  have hcont : Continuous (fun y ↦ f y * star (ψ (u - y))) :=
    hf_cont.mul (hψ_cont.comp (continuous_const.sub continuous_id)).star
  rw [hq] at hInt ⊢
  exact twoSidedQLCTInv_twoSidedQLCT_of_continuous h₁ h₂ hcont
    (integrable_mul_star_sub_of_memLp hf hψ u) hInt x

/-! ### 2. Specializations of the Q-LCST (Section 3.1) -/

/-- Non-degeneracy of the planar rotation matrix `Matrix.SpecialLinearGroup.rotation θ` whenever
`θ` is not an integer multiple of `π`. -/
theorem rotation_zero_one_ne_zero {θ : ℝ} (hθ : ∀ n : ℤ, θ ≠ n * Real.pi) :
    Matrix.SpecialLinearGroup.rotation θ 0 1 ≠ 0 := by
  rw [Matrix.SpecialLinearGroup.coe_rotation]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hθ n hn.symm

/-- **Quaternion fractional S-transform specialization** of `qLCST` at
`M₁ = Matrix.SpecialLinearGroup.rotation θ₁`, `M₂ = Matrix.SpecialLinearGroup.rotation θ₂`
(`θ₁, θ₂ ∉ πℤ`). -/
theorem qLCST_rotation_eq (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    {θ₁ θ₂ : ℝ} (hθ₁ : ∀ n : ℤ, θ₁ ≠ n * Real.pi) (hθ₂ : ∀ n : ℤ, θ₂ ≠ n * Real.pi)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ (Matrix.SpecialLinearGroup.rotation θ₁) (Matrix.SpecialLinearGroup.rotation θ₂)
        (rotation_zero_one_ne_zero hθ₁) (rotation_zero_one_ne_zero hθ₂) f u w =
      (1 / (2 * Real.pi * Real.sqrt (|Real.sin θ₁| * |Real.sin θ₂|))) •
        (NormedSpace.exp
            ((Real.cos θ₁ / (2 * Real.sin θ₁) * w 0 ^ 2 - Real.pi / 4) • quatI) *
          twoSidedQFT (qlctInnerChirp
            (Matrix.SpecialLinearGroup.rotation θ₁) (Matrix.SpecialLinearGroup.rotation θ₂)
            (rotation_zero_one_ne_zero hθ₁) (rotation_zero_one_ne_zero hθ₂)
            (fun x ↦ f x * star (Ψ (u - x) w)))
            (qlctScaleEquiv
              (Matrix.SpecialLinearGroup.rotation θ₁) (Matrix.SpecialLinearGroup.rotation θ₂)
              (rotation_zero_one_ne_zero hθ₁) (rotation_zero_one_ne_zero hθ₂) w) *
          NormedSpace.exp
            ((Real.cos θ₂ / (2 * Real.sin θ₂) * w 1 ^ 2 - Real.pi / 4) • quatJ)) := by
  rw [qLCST_eq_twoSidedQLCT, twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT
    (rotation_zero_one_ne_zero hθ₁) (rotation_zero_one_ne_zero hθ₂),
    qlctOuterChirp_def]
  simp only [Function.comp_apply, Matrix.SpecialLinearGroup.coe_rotation,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- **Quaternion Fresnel S-transform specialization** of `qLCST` at upper-triangular
transvections `Matrix.SpecialLinearGroup.transvection (0 ≠ 1) b₁, b₂` (`b₁, b₂ ≠ 0`). -/
theorem qLCST_transvection_eq (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    let hij : (0 : Fin 2) ≠ 1 := by decide
    let h₁ : Matrix.SpecialLinearGroup.transvection hij b₁ 0 1 ≠ 0 := by
      simp [Matrix.SpecialLinearGroup.transvection_coe, hb₁]
    let h₂ : Matrix.SpecialLinearGroup.transvection hij b₂ 0 1 ≠ 0 := by
      simp [Matrix.SpecialLinearGroup.transvection_coe, hb₂]
    qLCST Ψ (Matrix.SpecialLinearGroup.transvection hij b₁)
        (Matrix.SpecialLinearGroup.transvection hij b₂) h₁ h₂ f u w =
      (1 / (2 * Real.pi * Real.sqrt (|b₁| * |b₂|))) •
        (NormedSpace.exp ((1 / (2 * b₁) * w 0 ^ 2 - Real.pi / 4) • quatI) *
          twoSidedQFT (qlctInnerChirp
            (Matrix.SpecialLinearGroup.transvection hij b₁)
            (Matrix.SpecialLinearGroup.transvection hij b₂) h₁ h₂
            (fun x ↦ f x * star (Ψ (u - x) w)))
            (qlctScaleEquiv
              (Matrix.SpecialLinearGroup.transvection hij b₁)
              (Matrix.SpecialLinearGroup.transvection hij b₂) h₁ h₂ w) *
          NormedSpace.exp ((1 / (2 * b₂) * w 1 ^ 2 - Real.pi / 4) • quatJ)) := by
  intro hij h₁ h₂
  rw [qLCST_eq_twoSidedQLCT, twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂, qlctOuterChirp_def]
  simp only [Function.comp_apply, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.single_apply_same,
    Matrix.one_apply_eq]
  simp

/-- **Quaternion S-transform specialization** of `qLCST` at
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix`, expressed via the two-sided quaternionic
Fourier transform `twoSidedQFT`. -/
theorem qLCST_fourierMatrix_eq (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ Matrix.SpecialLinearGroup.fourierMatrix Matrix.SpecialLinearGroup.fourierMatrix
        (by simp) (by simp) f u w =
      (1 / (2 * Real.pi)) •
        (NormedSpace.exp (-(Real.pi / 4) • quatI) *
          twoSidedQFT (fun x ↦ f x * star (Ψ (u - x) w)) ((2 * Real.pi)⁻¹ • w) *
          NormedSpace.exp (-(Real.pi / 4) • quatJ)) := by
  rw [qLCST_eq_twoSidedQLCT, twoSidedQLCT_fourierMatrix_eq]

/-! ### 3. Window `L²` energy (Section 3.3, eq. (3.16)) -/

/-- The `L²` window energy `Λ_ψ = ∫ u, ‖ψ u‖ ^ 2` of a quaternion window `ψ : ℝ² → ℍ`. -/
def windowEnergy (ψ : EuclideanSpace ℝ (Fin 2) → ℍ) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin 2), ‖ψ u‖ ^ 2

/-- Unfolding identity for `windowEnergy`. -/
theorem windowEnergy_def (ψ : EuclideanSpace ℝ (Fin 2) → ℍ) :
    windowEnergy ψ = ∫ u : EuclideanSpace ℝ (Fin 2), ‖ψ u‖ ^ 2 := by rfl

/-- Non-negativity of `windowEnergy`. -/
@[simp] theorem windowEnergy_nonneg (ψ : EuclideanSpace ℝ (Fin 2) → ℍ) :
    0 ≤ windowEnergy ψ := by
  rw [windowEnergy_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Strict positivity `0 < windowEnergy ψ` for any `L²` window `ψ` that is not almost-everywhere
zero. -/
theorem windowEnergy_pos {ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hψ : MemLp ψ 2 volume) (hne : ¬ (ψ =ᵐ[volume] 0)) :
    0 < windowEnergy ψ := by
  rw [windowEnergy_def]
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖ψ u‖ ^ 2) volume :=
    hψ.integrable_norm_pow two_ne_zero
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ hne ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0.symm
  exact hae.mono fun u hu ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hu)

/-! ### 4. Counterexamples for equations (2.7) and (3.5) -/

private def coeRealQuatCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by simp [Algebra.linearMap_apply]

private lemma coeRealQuatCLM_apply (r : ℝ) : coeRealQuatCLM r = (r : ℍ) := rfl

private def reQuatCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
    rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
      normSq_def']
    simp only [QuaternionAlgebra.reₗ_apply]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])

private lemma reQuatCLM_apply (q : ℍ) : reQuatCLM q = q.re := rfl

private def gaussianSchwartz : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  (SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)).postcompCLM
    (coeRealQuatCLM.comp Complex.reCLM)

private lemma gaussianSchwartz_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianSchwartz x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  change coeRealQuatCLM (Complex.reCLM (SchwartzMap.gaussian (b := (Real.pi : ℂ)) _ x)) = _
  rw [SchwartzMap.gaussian_apply, Complex.reCLM_apply,
    show (-↑Real.pi * ↑‖x‖ ^ 2 : ℂ) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re, coeRealQuatCLM_apply]

private lemma integral_gaussianSchwartz :
    (∫ x : EuclideanSpace ℝ (Fin 2), (gaussianSchwartz x : ℍ)) = 1 := by
  have h0 := twoSidedQFT_gaussian (0 : EuclideanSpace ℝ (Fin 2))
  rw [norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, coe_one] at h0
  rw [← h0, twoSidedQFT_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [gaussianSchwartz_apply])

private lemma gaussianSchwartz_ne_ae_zero :
    ¬ ((gaussianSchwartz : EuclideanSpace ℝ (Fin 2) → ℍ) =ᵐ[volume] 0) := fun h0 ↦
  zero_ne_one ((integral_eq_zero_of_ae h0).symm.trans integral_gaussianSchwartz)

private lemma hasTemperateGrowth_exp_smul_quat {θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hθ : θ.HasTemperateGrowth) {u : ℍ}
    (hexp : ∀ θ₀ : ℝ, NormedSpace.exp (θ₀ • u) = ↑(Real.cos θ₀) + Real.sin θ₀ • u) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp (θ x • u)).HasTemperateGrowth := by
  have hcos : (fun x ↦ Real.cos (θ x) • (1 : ℍ)).HasTemperateGrowth :=
    (Real.hasTemperateGrowth_cos.comp hθ).smul (Function.HasTemperateGrowth.const (1 : ℍ))
  have hsin : (fun x ↦ Real.sin (θ x) • u).HasTemperateGrowth :=
    (Real.hasTemperateGrowth_sin.comp hθ).smul (Function.HasTemperateGrowth.const u)
  have heq : (fun x ↦ NormedSpace.exp (θ x • u)) =
      (fun x ↦ Real.cos (θ x) • (1 : ℍ)) + fun x ↦ Real.sin (θ x) • u := by
    funext x; dsimp only [Pi.add_apply]; rw [hexp]; ext <;> simp
  rw [heq]; exact hcos.add hsin

private lemma hasTemperateGrowth_lctKernel_left_zero (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0)
    {u : ℍ} (hexp : ∀ θ₀ : ℝ, NormedSpace.exp (θ₀ • u) = ↑(Real.cos θ₀) + Real.sin θ₀ • u)
    (i : Fin 2) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ lctKernel M hB u (x i) 0).HasTemperateGrowth := by
  have hθ : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      M 0 0 / (2 * M 0 1) * x i ^ 2 - Real.pi / 4).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (M 0 0 / (2 * M 0 1))).mul
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasTemperateGrowth.pow 2)).sub
      (Function.HasTemperateGrowth.const (Real.pi / 4))
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ lctKernel M hB u (x i) 0) =
      fun x ↦ (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) •
        NormedSpace.exp ((M 0 0 / (2 * M 0 1) * x i ^ 2 - Real.pi / 4) • u) := by
    funext x; rw [lctKernel_def]; congr 3; ring
  rw [heq]
  exact (Function.HasTemperateGrowth.const
    (1 / Real.sqrt (2 * Real.pi * |M 0 1|))).smul (hasTemperateGrowth_exp_smul_quat hθ hexp)

private def exMat2111 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; norm_num⟩

private lemma exMat2111_00 : exMat2111 0 0 = 2 := rfl
private lemma exMat2111_01 : exMat2111 0 1 = 1 := rfl
private lemma exMat2111_11 : exMat2111 1 1 = 1 := rfl

/-- **Counterexample to the transposed inverse QLCT kernel**: for
`M₁ = M₂ = Matrix.of (2, 1; 1, 1)` (`A = 2 ≠ 1 = D`) and a non-zero Schwartz signal `f` whose
two-sided QLCT is a modulated Gaussian, substituting the transposed kernel arguments `(u_s, x_s)`
into `twoSidedQLCTInv` fails to recover `f x` at `x = 0`. -/
theorem twoSidedQLCTInv_literal_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Integrable (twoSidedQLCT M₁ M₂ h₁ h₂ f) volume ∧
      Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
        lctKernel M₁ h₁ (-quatI) (u 0) (x 0) * twoSidedQLCT M₁ M₂ h₁ h₂ f u *
          lctKernel M₂ h₂ (-quatJ) (u 1) (x 1)) volume ∧
      (∫ u : EuclideanSpace ℝ (Fin 2),
        lctKernel M₁ h₁ (-quatI) (u 0) (x 0) * twoSidedQLCT M₁ M₂ h₁ h₂ f u *
          lctKernel M₂ h₂ (-quatJ) (u 1) (x 1)) ≠ f x := by
  have hM : exMat2111 0 1 ≠ 0 := by rw [exMat2111_01]; norm_num
  let gS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ)
      (Function.HasTemperateGrowth.mul
        (hasTemperateGrowth_lctKernel_left_zero exMat2111 hM exp_smul_quatI 0)
        (hasTemperateGrowth_lctKernel_left_zero exMat2111 hM exp_smul_quatJ 1))
      gaussianSchwartz
  let fS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    (twoSidedQLCTSchwartz exMat2111 exMat2111 hM hM).symm gS
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑fS
  have hgS_apply (u : EuclideanSpace ℝ (Fin 2)) :
      gS u = Real.exp (-Real.pi * ‖u‖ ^ 2) •
        (lctKernel exMat2111 hM quatI (u 0) 0 * lctKernel exMat2111 hM quatJ (u 1) 0) := by
    change gaussianSchwartz u *
      (lctKernel exMat2111 hM quatI (u 0) 0 * lctKernel exMat2111 hM quatJ (u 1) 0) = _
    rw [gaussianSchwartz_apply, coe_mul_eq_smul]
  have htrans : twoSidedQLCT exMat2111 exMat2111 hM hM f = ⇑gS := by
    funext u
    dsimp only [f]
    rw [← twoSidedQLCTSchwartz_apply exMat2111 exMat2111 hM hM fS u]
    exact congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ↦ h u)
      ((twoSidedQLCTSchwartz exMat2111 exMat2111 hM hM).apply_symm_apply gS)
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hzero : twoSidedQLCT exMat2111 exMat2111 hM hM f 0 = 0 := by
      rw [twoSidedQLCT_congr_ae exMat2111 exMat2111 hM hM h0 0, twoSidedQLCT_def]
      simp
    rw [htrans, hgS_apply, norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, one_smul] at hzero
    have hnorm :
        ‖lctKernel exMat2111 hM quatI 0 0 * lctKernel exMat2111 hM quatJ 0 0‖ = 0 := by
      have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
      have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
      rw [h00, h01] at hzero
      rw [hzero, norm_zero]
    rw [norm_mul, norm_lctKernel re_quatI norm_quatI hM, norm_lctKernel re_quatJ norm_quatJ hM,
      exMat2111_01, abs_one, mul_one] at hnorm
    have hpos : 0 < 1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi)) := by positivity
    linarith
  have htrans_int : Integrable (twoSidedQLCT exMat2111 exMat2111 hM hM f) volume := by
    rw [htrans]; exact gS.integrable
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  have hswap_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel exMat2111 hM (-quatI) (u 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) *
        twoSidedQLCT exMat2111 exMat2111 hM hM f u *
        lctKernel exMat2111 hM (-quatJ) (u 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    rw [htrans, h00, h01]
    have hu0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hu1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (((continuous_lctKernel_left exMat2111 hM (-quatI) 0).comp hu0).mul gS.continuous).mul
      ((continuous_lctKernel_left exMat2111 hM (-quatJ) 0).comp hu1)
  have hswap_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel exMat2111 hM (-quatI) (u 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) *
        twoSidedQLCT exMat2111 exMat2111 hM hM f u *
        lctKernel exMat2111 hM (-quatJ) (u 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1)) volume := by
    refine (htrans_int.norm.const_mul (1 / (2 * Real.pi))).mono' hswap_cont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hsq : 1 / Real.sqrt (2 * Real.pi) * ‖twoSidedQLCT exMat2111 exMat2111 hM hM f u‖ *
        (1 / Real.sqrt (2 * Real.pi)) =
        1 / (2 * Real.pi) * ‖twoSidedQLCT exMat2111 exMat2111 hM hM f u‖ := by
      rw [mul_right_comm, one_div_mul_one_div, ← sq, Real.sq_sqrt (by positivity), mul_comm]
    rw [norm_mul, norm_mul, norm_lctKernel (by simp) (by simp) hM,
      norm_lctKernel (by simp) (by simp) hM, exMat2111_01, abs_one, mul_one, hsq]
  refine ⟨exMat2111, exMat2111, hM, hM, f, 0, fS.continuous, fS.integrable, fS.memLp 2, hf_ne,
    htrans_int, hswap_int, ?_⟩
  have hk_star_mul (a : ℝ) :
      lctKernel exMat2111 hM (-quatI) a 0 * lctKernel exMat2111 hM quatI a 0 =
        ((1 / (2 * Real.pi) : ℝ) : ℍ) := by
    rw [← star_lctKernel re_quatI norm_quatI, star_mul_self, normSq_eq_norm_mul_self,
      norm_lctKernel re_quatI norm_quatI hM, exMat2111_01, abs_one, mul_one, one_div_mul_one_div,
      ← sq, Real.sq_sqrt (by positivity), one_div]
  have hk_mul_star (b : ℝ) :
      lctKernel exMat2111 hM quatJ b 0 * lctKernel exMat2111 hM (-quatJ) b 0 =
        ((1 / (2 * Real.pi) : ℝ) : ℍ) := by
    rw [← star_lctKernel re_quatJ norm_quatJ, self_mul_star, normSq_eq_norm_mul_self,
      norm_lctKernel re_quatJ norm_quatJ hM, exMat2111_01, abs_one, mul_one, one_div_mul_one_div,
      ← sq, Real.sq_sqrt (by positivity), one_div]
  have hgauss_real_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖u‖ ^ 2)) volume :=
    (reQuatCLM.integrable_comp (gaussianSchwartz.integrable (μ := volume))).congr
      (Eventually.of_forall fun u ↦ by
        dsimp only [reQuatCLM_apply]; rw [gaussianSchwartz_apply, re_coe])
  have hgauss_real_val :
      (∫ u : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖u‖ ^ 2)) = 1 := by
    have hcomm := reQuatCLM.integral_comp_comm (gaussianSchwartz.integrable (μ := volume))
    rw [integral_gaussianSchwartz] at hcomm
    have hre1 : reQuatCLM (1 : ℍ) = 1 := by simp [reQuatCLM_apply]
    rw [hre1] at hcomm
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)) hcomm
    dsimp only [reQuatCLM_apply]; rw [gaussianSchwartz_apply, re_coe]
  have hswap_val : (∫ u : EuclideanSpace ℝ (Fin 2),
      lctKernel exMat2111 hM (-quatI) (u 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) *
        twoSidedQLCT exMat2111 exMat2111 hM hM f u *
        lctKernel exMat2111 hM (-quatJ) (u 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      (((1 / (2 * Real.pi)) ^ 2 : ℝ) : ℍ) := by
    have hpt (u : EuclideanSpace ℝ (Fin 2)) :
        lctKernel exMat2111 hM (-quatI) (u 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) *
          twoSidedQLCT exMat2111 exMat2111 hM hM f u *
          lctKernel exMat2111 hM (-quatJ) (u 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) =
          (1 / (2 * Real.pi)) ^ 2 • (gaussianSchwartz u : ℍ) := by
      rw [htrans, hgS_apply, h00, h01, mul_smul_comm, smul_mul_assoc,
        ← mul_assoc (lctKernel exMat2111 hM (-quatI) (u 0) 0),
        mul_assoc (lctKernel exMat2111 hM (-quatI) (u 0) 0 * lctKernel exMat2111 hM quatI (u 0) 0),
        hk_star_mul, hk_mul_star, gaussianSchwartz_apply, ← coe_mul_eq_smul,
        ← coe_mul_eq_smul]
      simp only [← coe_mul]
      congr 1; ring
    simp_rw [hpt]
    rw [integral_smul, integral_gaussianSchwartz, ← coe_mul_eq_smul, mul_one]
  have hinv_f0 : f 0 = ∫ u : EuclideanSpace ℝ (Fin 2),
      lctKernel exMat2111 hM (-quatI) ((0 : EuclideanSpace ℝ (Fin 2)) 0) (u 0) * gS u *
        lctKernel exMat2111 hM (-quatJ) ((0 : EuclideanSpace ℝ (Fin 2)) 1) (u 1) := by
    have h1 := twoSidedQLCTSchwartz_symm_apply exMat2111 exMat2111 hM hM gS 0
    change f 0 = twoSidedQLCTInv exMat2111 exMat2111 hM hM gS 0 at h1
    rw [h1, twoSidedQLCTInv_def]
  have hk_true_I (a : ℝ) :
      lctKernel exMat2111 hM (-quatI) 0 a * lctKernel exMat2111 hM quatI a 0 =
        (1 / (2 * Real.pi)) • NormedSpace.exp ((a ^ 2 / 2) • quatI) := by
    rw [lctKernel_def, lctKernel_def, exMat2111_00, exMat2111_01, exMat2111_11, abs_one, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg, ← neg_smul, ← exp_smul_quatI_add,
      one_div_mul_one_div, ← sq, Real.sq_sqrt (by positivity)]
    congr 3; ring
  have hk_true_J (b : ℝ) :
      lctKernel exMat2111 hM quatJ b 0 * lctKernel exMat2111 hM (-quatJ) 0 b =
        (1 / (2 * Real.pi)) • NormedSpace.exp ((b ^ 2 / 2) • quatJ) := by
    rw [lctKernel_def, lctKernel_def, exMat2111_00, exMat2111_01, exMat2111_11, abs_one, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg, ← neg_smul, ← exp_smul_quatJ_add,
      one_div_mul_one_div, ← sq, Real.sq_sqrt (by positivity)]
    congr 3; ring
  let H : EuclideanSpace ℝ (Fin 2) → ℍ := fun u ↦
    lctKernel exMat2111 hM (-quatI) ((0 : EuclideanSpace ℝ (Fin 2)) 0) (u 0) * gS u *
      lctKernel exMat2111 hM (-quatJ) ((0 : EuclideanSpace ℝ (Fin 2)) 1) (u 1)
  have hH_int : Integrable H volume := by
    have hu0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hu1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hH_cont : Continuous H := by
      dsimp only [H]; rw [h00, h01]
      exact (((continuous_lctKernel_right exMat2111 hM (-quatI) 0).comp hu0).mul gS.continuous).mul
        ((continuous_lctKernel_right exMat2111 hM (-quatJ) 0).comp hu1)
    refine (gS.integrable.norm.const_mul (1 / (2 * Real.pi))).mono' hH_cont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hsq : 1 / Real.sqrt (2 * Real.pi) * ‖gS u‖ * (1 / Real.sqrt (2 * Real.pi)) =
        1 / (2 * Real.pi) * ‖gS u‖ := by
      rw [mul_right_comm, one_div_mul_one_div, ← sq, Real.sq_sqrt (by positivity), mul_comm]
    dsimp only [H]
    rw [norm_mul, norm_mul, norm_lctKernel (by simp) (by simp) hM,
      norm_lctKernel (by simp) (by simp) hM, exMat2111_01, abs_one, mul_one, hsq]
  have hre_exp (a b : ℝ) :
      (NormedSpace.exp (a • quatI) * NormedSpace.exp (b • quatJ)).re =
        Real.cos a * Real.cos b := by
    rw [exp_smul_quatI, exp_smul_quatJ, QuaternionAlgebra.re_mul]
    simp [quatI_def, quatJ_def]
  have hH_re (u : EuclideanSpace ℝ (Fin 2)) :
      reQuatCLM (H u) = Real.exp (-Real.pi * ‖u‖ ^ 2) * (1 / (2 * Real.pi)) ^ 2 *
        (Real.cos (u 0 ^ 2 / 2) * Real.cos (u 1 ^ 2 / 2)) := by
    dsimp only [H]
    rw [h00, h01, hgS_apply, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc (lctKernel exMat2111 hM (-quatI) 0 (u 0)),
      mul_assoc (lctKernel exMat2111 hM (-quatI) 0 (u 0) * lctKernel exMat2111 hM quatI (u 0) 0),
      hk_true_I, hk_true_J, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      reQuatCLM_apply, re_smul, hre_exp, smul_eq_mul]
    ring
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    Real.exp (-Real.pi * ‖u‖ ^ 2) * (1 / (2 * Real.pi)) ^ 2 *
      (1 - Real.cos (u 0 ^ 2 / 2) * Real.cos (u 1 ^ 2 / 2))
  have hφ_cont : Continuous φ := by
    have hu0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hu1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    dsimp only [φ]
    fun_prop
  have hφ_int : Integrable φ volume := by
    have heq : φ = fun u ↦ (1 / (2 * Real.pi)) ^ 2 * Real.exp (-Real.pi * ‖u‖ ^ 2) -
        reQuatCLM (H u) := by
      funext u; rw [hH_re]; dsimp only [φ]; ring
    rw [heq]
    exact (hgauss_real_int.const_mul ((1 / (2 * Real.pi)) ^ 2)).sub
      (reQuatCLM.integrable_comp hH_int)
  have hφ_nonneg (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ φ u := by
    have hcos1 := Real.abs_cos_le_one (u 0 ^ 2 / 2)
    have hcos2 := Real.abs_cos_le_one (u 1 ^ 2 / 2)
    have hprod_le : Real.cos (u 0 ^ 2 / 2) * Real.cos (u 1 ^ 2 / 2) ≤ 1 := by
      calc Real.cos (u 0 ^ 2 / 2) * Real.cos (u 1 ^ 2 / 2)
          ≤ |Real.cos (u 0 ^ 2 / 2) * Real.cos (u 1 ^ 2 / 2)| := le_abs_self _
        _ = |Real.cos (u 0 ^ 2 / 2)| * |Real.cos (u 1 ^ 2 / 2)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hcos1 hcos2 (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    dsimp only [φ]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sub_nonneg.mpr hprod_le)
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu0 : u₀ 0 = 1 := by simp [u₀]
  have hu1 : u₀ 1 = 0 := by simp [u₀]
  have hcos_lt : Real.cos (1 / 2) < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨by norm_num, by linarith [Real.two_le_pi]⟩ (by norm_num : (0 : ℝ) < 1 / 2)
  have hφ_pos : 0 < ∫ u : EuclideanSpace ℝ (Fin 2), φ u := by
    rw [integral_pos_iff_support_of_nonneg hφ_nonneg hφ_int]
    refine (isOpen_ne_fun hφ_cont continuous_const).measure_pos volume ⟨u₀, ?_⟩
    change φ u₀ ≠ 0
    dsimp only [φ]
    rw [hu0, hu1, one_pow, zero_pow two_ne_zero, zero_div, Real.cos_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 (by positivity)))
      (sub_ne_zero.mpr hcos_lt.ne')
  have hφ_val : (∫ u : EuclideanSpace ℝ (Fin 2), φ u) =
      (1 / (2 * Real.pi)) ^ 2 - (f 0).re := by
    have heq : φ = fun u ↦ (1 / (2 * Real.pi)) ^ 2 * Real.exp (-Real.pi * ‖u‖ ^ 2) -
        reQuatCLM (H u) := by
      funext u; rw [hH_re]; dsimp only [φ]; ring
    rw [heq, integral_sub (hgauss_real_int.const_mul _) (reQuatCLM.integrable_comp hH_int),
      integral_const_mul, hgauss_real_val, mul_one, reQuatCLM.integral_comp_comm hH_int,
      reQuatCLM_apply, ← hinv_f0]
  rw [hswap_val]
  intro hcontra
  have hre_eq := congrArg QuaternionAlgebra.re hcontra
  rw [re_coe] at hre_eq
  linarith

private lemma integrable_exp_smul_qLCST (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (u : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖w₀‖ ^ 2) • qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w₀) volume := by
  let C : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) *
    (Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖ψ x‖ ^ 2))
  have hgauss_real_int : Integrable (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖w₀‖ ^ 2)) volume :=
    (reQuatCLM.integrable_comp (gaussianSchwartz.integrable (μ := volume))).congr
      (Eventually.of_forall fun w₀ ↦ by
        dsimp only [reQuatCLM_apply]; rw [gaussianSchwartz_apply, re_coe])
  have hq_eq : (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w₀) =
      twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
    funext fun w₀ ↦ qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w₀
  have hq_cont : Continuous (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w₀) := by
    rw [hq_eq]
    exact continuous_twoSidedQLCT M₁ M₂ h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u)
  have hcont : Continuous (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖w₀‖ ^ 2) • qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w₀) :=
    (Real.continuous_exp.comp (by fun_prop)).smul hq_cont
  refine (hgauss_real_int.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun w₀ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm C]
  exact mul_le_mul_of_nonneg_left (norm_qLCST_le_of_memLp M₁ M₂ h₁ h₂ hf hψ u w₀)
    (Real.exp_pos _).le

private lemma integrable_qLCST_integrand (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (u w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * star (g (u - x)) *
        lctKernel M₂ h₂ quatJ (x 1) (w 1)) volume := by
  have hfg : Integrable (fun x ↦ f x * star (g (u - x))) volume :=
    integrable_mul_star_sub_of_memLp hf hg u
  have hL : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₁ h₁ quatI (x 0) (w 0) :=
    (continuous_lctKernel_left M₁ h₁ quatI (w 0)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hR : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₂ h₂ quatJ (x 1) (w 1) :=
    (continuous_lctKernel_left M₂ h₂ quatJ (w 1)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  let c : ℝ := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) *
    (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|))
  refine (hfg.norm.const_mul c).mono'
    (((hL.aestronglyMeasurable.mul hfg.aestronglyMeasurable).mul
      hR.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply, mul_assoc]))
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [c]
  rw [mul_assoc (lctKernel M₁ h₁ quatI (x 0) (w 0)), norm_mul, norm_mul,
    norm_lctKernel re_quatI norm_quatI h₁, norm_lctKernel re_quatJ norm_quatJ h₂]
  nlinarith [norm_nonneg (f x * star (g (u - x)))]

/-- **Counterexample to the `w`-dependent Q-LCST inversion formula**: for the unit-integral
two-component Gaussian window `Ψ t w = f t + exp (-π ‖w‖²) • ((t 0 * exp (-π ‖t‖²)) • i)`
(which satisfies `∫ t, Ψ t w₀ = 1` for every `w₀ ∈ ℝ²`) and the unit Gaussian signal
`f t = (exp (-π ‖t‖²) : ℍ)`, the left-hand side `f x * star (Ψ (u - x) w)` varies with `w` at
`u = e₀, x = 0`, whereas `twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST Ψ M₁ M₂ h₁ h₂ f u) x` is
independent of `w`. -/
theorem qLCST_inv_w_dep_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
      (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u x w : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous (Function.uncurry Ψ) ∧
      (∀ w₀, Integrable (fun t ↦ Ψ t w₀) volume ∧ MemLp (fun t ↦ Ψ t w₀) 2 volume ∧
        ¬ ((fun t ↦ Ψ t w₀) =ᵐ[volume] 0) ∧ (∫ t : EuclideanSpace ℝ (Fin 2), Ψ t w₀) = 1) ∧
      Integrable (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦ qLCST Ψ M₁ M₂ h₁ h₂ f u w₀) volume ∧
      f x * star (Ψ (u - x) w) ≠
        twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST Ψ M₁ M₂ h₁ h₂ f u) x := by
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  have hF : F 0 1 ≠ 0 := by simp [F]
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let ψ₁S : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ)
      (((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasTemperateGrowth).smul
        (Function.HasTemperateGrowth.const quatI))
      gaussianSchwartz
  let ψ₁ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑ψ₁S
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ :=
    fun t w ↦ f t + Real.exp (-Real.pi * ‖w‖ ^ 2) • ψ₁ t
  have hf_mem : MemLp f 2 volume := gaussianSchwartz.memLp 2 volume
  have hψ₁_mem : MemLp ψ₁ 2 volume := ψ₁S.memLp 2 volume
  have hψ₁_apply (t : EuclideanSpace ℝ (Fin 2)) :
      ψ₁ t = (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI := by
    change gaussianSchwartz t * (t 0 • quatI) = _
    rw [gaussianSchwartz_apply, coe_mul_eq_smul, smul_smul, mul_comm]
  have hψ₁_int0 : (∫ t : EuclideanSpace ℝ (Fin 2), ψ₁ t) = 0 := by
    have hneg_fn : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ψ₁ (-t)) = fun t ↦ -(ψ₁ t) := by
      funext t
      rw [hψ₁_apply, hψ₁_apply, PiLp.neg_apply, norm_neg, neg_mul, neg_smul]
    have hneg_eq : (∫ t : EuclideanSpace ℝ (Fin 2), ψ₁ (-t)) =
        ∫ t : EuclideanSpace ℝ (Fin 2), ψ₁ t :=
      integral_neg_eq_self ψ₁ volume
    rw [hneg_fn, integral_neg] at hneg_eq
    have h2 : (2 : ℝ) • ∫ t : EuclideanSpace ℝ (Fin 2), ψ₁ t = 0 := by
      rw [two_smul]; nth_rw 2 [← hneg_eq]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    (gaussianSchwartz.continuous.comp continuous_fst).add
      ((Real.continuous_exp.comp (by fun_prop : Continuous fun p :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ -Real.pi * ‖p.2‖ ^ 2)).smul
        (ψ₁S.continuous.comp continuous_fst))
  have hΨ_reg (w₀ : EuclideanSpace ℝ (Fin 2)) :
      Integrable (fun t ↦ Ψ t w₀) volume ∧ MemLp (fun t ↦ Ψ t w₀) 2 volume ∧
        ¬ ((fun t ↦ Ψ t w₀) =ᵐ[volume] 0) ∧ (∫ t : EuclideanSpace ℝ (Fin 2), Ψ t w₀) = 1 := by
    have hterm_int : Integrable (fun t ↦ Real.exp (-Real.pi * ‖w₀‖ ^ 2) • ψ₁ t) volume :=
      (ψ₁S.integrable (μ := volume)).smul (Real.exp (-Real.pi * ‖w₀‖ ^ 2))
    have hint : Integrable (fun t ↦ Ψ t w₀) volume :=
      (gaussianSchwartz.integrable (μ := volume)).add hterm_int
    have hmem : MemLp (fun t ↦ Ψ t w₀) 2 volume :=
      hf_mem.add (hψ₁_mem.const_smul (Real.exp (-Real.pi * ‖w₀‖ ^ 2)))
    have hunit : (∫ t : EuclideanSpace ℝ (Fin 2), Ψ t w₀) = 1 := by
      change (∫ t : EuclideanSpace ℝ (Fin 2),
          f t + Real.exp (-Real.pi * ‖w₀‖ ^ 2) • ψ₁ t) = 1
      rw [integral_add (gaussianSchwartz.integrable (μ := volume)) hterm_int,
        integral_smul, integral_gaussianSchwartz, hψ₁_int0, smul_zero, add_zero]
    refine ⟨hint, hmem, fun h0 ↦ ?_, hunit⟩
    have hz : (∫ t : EuclideanSpace ℝ (Fin 2), Ψ t w₀) = 0 := integral_eq_zero_of_ae h0
    rw [hunit] at hz
    exact one_ne_zero hz
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hq_split (w₀ : EuclideanSpace ℝ (Fin 2)) :
      qLCST Ψ F F hF hF f u₀ w₀ =
        qLCST (fun t _ ↦ f t) F F hF hF f u₀ w₀ +
          Real.exp (-Real.pi * ‖w₀‖ ^ 2) • qLCST (fun t _ ↦ ψ₁ t) F F hF hF f u₀ w₀ := by
    rw [qLCST_def, qLCST_def, qLCST_def, ← integral_smul,
      ← integral_add (integrable_qLCST_integrand F F hF hF hf_mem hf_mem u₀ w₀)]
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Ψ]
      rw [star_add, Quaternion.star_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    · exact (integrable_qLCST_integrand F F hF hF hf_mem hψ₁_mem u₀ w₀).smul
        (Real.exp (-Real.pi * ‖w₀‖ ^ 2))
  let gfSub : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.compCLM ℝ
      ((Function.HasTemperateGrowth.const u₀).sub Function.HasTemperateGrowth.id)
      ⟨1, 1 + ‖u₀‖, fun y ↦ by
        change ‖y‖ ≤ (1 + ‖u₀‖) * (1 + ‖u₀ - y‖) ^ 1
        have htri : ‖y‖ ≤ ‖u₀‖ + ‖u₀ - y‖ := by
          simpa [sub_sub_cancel] using norm_sub_le u₀ (u₀ - y)
        rw [pow_one]
        nlinarith [norm_nonneg u₀, norm_nonneg (u₀ - y)]⟩
      gaussianSchwartz
  let fSliceS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) gfSub.hasTemperateGrowth
      gaussianSchwartz
  have hfSlice_apply (x : EuclideanSpace ℝ (Fin 2)) :
      fSliceS x = f x * star (f (u₀ - x)) := by
    change gaussianSchwartz x * gaussianSchwartz (u₀ - x) = _
    rw [show star (f (u₀ - x)) = f (u₀ - x) by simp [f, gaussianSchwartz_apply, star_coe]]
  have hq0_int : Integrable (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      qLCST (fun t _ ↦ f t) F F hF hF f u₀ w₀) volume := by
    have heq : (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
        qLCST (fun t _ ↦ f t) F F hF hF f u₀ w₀) =
        ⇑(twoSidedQLCTSchwartz F F hF hF fSliceS) := by
      funext w₀
      rw [twoSidedQLCTSchwartz_apply, qLCST_eq_twoSidedQLCT]
      congr 1; funext x; exact (hfSlice_apply x).symm
    rw [heq]
    exact (twoSidedQLCTSchwartz F F hF hF fSliceS).integrable
  have hq1_int : Integrable (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖w₀‖ ^ 2) • qLCST (fun t _ ↦ ψ₁ t) F F hF hF f u₀ w₀) volume :=
    integrable_exp_smul_qLCST F F hF hF hf_mem hψ₁_mem u₀
  have hq_int :
      Integrable (fun w₀ : EuclideanSpace ℝ (Fin 2) ↦ qLCST Ψ F F hF hF f u₀ w₀) volume :=
    (hq0_int.add hq1_int).congr (Eventually.of_forall fun w₀ ↦ (hq_split w₀).symm)
  let rhs : ℍ := twoSidedQLCTInv F F hF hF (qLCST Ψ F F hF hF f u₀) 0
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [gaussianSchwartz_apply, norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, coe_one]
  have hnorm_u0 : ‖u₀‖ = 1 := by simp [u₀]
  have hu0_0 : u₀ 0 = 1 := by simp [u₀]
  have h_imI (w : EuclideanSpace ℝ (Fin 2)) :
      (f 0 * star (Ψ (u₀ - 0) w)).imI =
        -(Real.exp (-Real.pi * ‖w‖ ^ 2) * Real.exp (-Real.pi)) := by
    dsimp only [Ψ]
    rw [sub_zero, hf0, one_mul, star_add, Quaternion.star_smul, hψ₁_apply, hu0_0, hnorm_u0,
      one_pow, mul_one, one_mul, show f u₀ = (Real.exp (-Real.pi) : ℍ) by
        dsimp only [f]; rw [gaussianSchwartz_apply, hnorm_u0, one_pow, mul_one]]
    simp [star_coe, quatI_def]
  let w₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  by_cases hrhs : f 0 * star (Ψ (u₀ - 0) 0) = rhs
  · refine ⟨F, F, hF, hF, Ψ, f, u₀, 0, w₁,
      gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
      gaussianSchwartz_ne_ae_zero, hΨ_cont, hΨ_reg, hq_int, ?_⟩
    intro hcontra
    have h_eq : (f 0 * star (Ψ (u₀ - 0) w₁)).imI = (f 0 * star (Ψ (u₀ - 0) 0)).imI :=
      congrArg QuaternionAlgebra.imI (hcontra.trans hrhs.symm)
    rw [h_imI w₁, h_imI 0, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul,
      show ‖w₁‖ = 1 by simp [w₁], one_pow, mul_one] at h_eq
    have hexp_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
    have hexp_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
    nlinarith
  · refine ⟨F, F, hF, hF, Ψ, f, u₀, 0, 0,
      gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
      gaussianSchwartz_ne_ae_zero, hΨ_cont, hΨ_reg, hq_int, hrhs⟩

end Papers.arxiv_2110_02170
