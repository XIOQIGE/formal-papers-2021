module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.UniformDoeblinBridgeLinear

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian Bridge Factorization for Uniform-in-`N` Doeblin Bounds

This module proves the 1D and 2D finite-dimensional Gaussian bridge measure factorization
identities built on `Papers.«arxiv-2106.00953».UniformDoeblinBridgeLinear`:

1. **`lintegral_pi_gaussianReal_zero_one`**: expresses integration against the product standard
   Gaussian `Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)` as Lebesgue integration with the
   explicit product density `∏ k, gaussianPDFReal 0 1 (u k)`.
2. **`lintegral_gaussian1D_bridge` & `lintegral_gaussian2D_bridge`**: factors the `(m + 1)`-step
   free Gaussian transition product over `Fin m → Fin 2 → ℝ` into the 1-step total variance
   `N(0, σ² I₂)` density at `y₀ - x₀` times an expectation over i.i.d. standard normal vectors
   `u : Fin 2 → Fin (m + 1) → ℝ` driving the zero-sum Brownian bridge path.

## Main declarations

* `Papers.«arxiv-2106.00953».lintegral_pi_gaussianReal_zero_one`
* `Papers.«arxiv-2106.00953».rawPath1D`
* `Papers.«arxiv-2106.00953».lintegral_gaussian1D_bridge`,
  `Papers.«arxiv-2106.00953».lintegral_gaussian2D_bridge`

## Source correspondence

Supporting discrete probabilistic machinery for Section 4.3 (`thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section BridgeIntegral

/-- Product of `n` copies of `gaussianReal 0 1` expressed via the explicit product Gaussian density
over Lebesgue `volume` on `Fin n → ℝ`. -/
theorem lintegral_pi_gaussianReal_zero_one : ∀ (n : ℕ) {g : (Fin n → ℝ) → ℝ≥0∞},
    Measurable g →
    ∫⁻ u : Fin n → ℝ, g u ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      ∫⁻ u : Fin n → ℝ,
        g u * ∏ k : Fin n, ENNReal.ofReal (gaussianPDFReal 0 1 (u k)) ∂volume
  | 0, g, _ => by
    have huniq : (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) = (volume : Measure (Fin 0 → ℝ)) :=
      (Measure.pi_of_empty _ _).trans (Measure.volume_pi_eq_dirac isEmptyElim).symm
    simp [huniq]
  | n + 1, g, hg => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp_g : MeasurePreserving e
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).symm
    have hmp_v : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        (volume : Measure (Fin (n + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have he_eq : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hg_prod : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons p.1 p.2)) :=
      hg.comp (by fun_prop)
    rw [← hmp_g.lintegral_comp_emb e.measurableEmbedding]
    simp_rw [he_eq]
    rw [lintegral_prod (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons p.1 p.2)) hg_prod.aemeasurable]
    dsimp only
    have hdens_m : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
    have hinner_m : Measurable (fun r : ℝ ↦ ∫⁻ v : Fin n → ℝ,
        g (Fin.cons r v) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
      hg_prod.lintegral_prod_right'
    have houter : (∫⁻ r : ℝ,
          ∫⁻ v : Fin n → ℝ, g (Fin.cons r v) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          ∂gaussianReal 0 1) =
        ∫⁻ r : ℝ, gaussianPDF 0 1 r *
          ∫⁻ v : Fin n → ℝ, g (Fin.cons r v) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          ∂volume := by
      have hg01 : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
        gaussianReal_of_var_ne_zero 0 one_ne_zero
      calc (∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ, g (Fin.cons r v)
                ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∂gaussianReal 0 1)
          = ∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ, g (Fin.cons r v)
                ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
                ∂(volume.withDensity (gaussianPDF 0 1)) :=
            congrArg (fun μ : Measure ℝ ↦ ∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ, g (Fin.cons r v)
              ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∂μ) hg01
        _ = ∫⁻ r : ℝ, gaussianPDF 0 1 r *
                ∫⁻ v : Fin n → ℝ, g (Fin.cons r v) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
                ∂volume := by
            simpa only [Pi.mul_apply] using
              lintegral_withDensity_eq_lintegral_mul volume hdens_m hinner_m
    rw [houter]
    have hstep : (∫⁻ r : ℝ,
        (gaussianPDF 0 1 r * ∫⁻ v : Fin n → ℝ,
          g (Fin.cons r v) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ∂volume) =
        ∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ,
          g (Fin.cons r v) * ∏ k : Fin (n + 1),
            ENNReal.ofReal (gaussianPDFReal 0 1 ((Fin.cons r v : Fin (n + 1) → ℝ) k))
            ∂volume ∂volume := by
      refine lintegral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      dsimp only
      have hg_v : Measurable (fun v : Fin n → ℝ ↦ g (Fin.cons r v)) :=
        hg_prod.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_pi_gaussianReal_zero_one n hg_v, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ, gaussianPDF_def]
      ring
    have hFprod_meas : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
        g (e p) * ∏ k : Fin (n + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (e p k))) :=
      (hg.comp e.measurable).mul (Finset.measurable_prod _ fun k _ ↦ by fun_prop)
    rw [hstep]
    calc (∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ, g (Fin.cons r v) * ∏ k : Fin (n + 1),
              ENNReal.ofReal (gaussianPDFReal 0 1 ((Fin.cons r v : Fin (n + 1) → ℝ) k))
              ∂volume ∂volume)
        = ∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ,
            g (e (r, v)) * ∏ k : Fin (n + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (e (r, v) k))
            ∂volume ∂volume := by simp_rw [he_eq]
      _ = ∫⁻ p : ℝ × (Fin n → ℝ),
            g (e p) * ∏ k : Fin (n + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (e p k))
            ∂(volume.prod volume) :=
          (lintegral_prod _ hFprod_meas.aemeasurable).symm
      _ = ∫⁻ u : Fin (n + 1) → ℝ,
            g u * ∏ k : Fin (n + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (u k)) ∂volume :=
          hmp_v.lintegral_comp_emb e.measurableEmbedding (f := fun u : Fin (n + 1) → ℝ ↦
            g u * ∏ k : Fin (n + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (u k)))

/-- Endpoint-extended discrete trajectory from `x₀` through `ξ : Fin m → ℝ` to `y₀`. -/
def rawPath1D (m : ℕ) (x₀ y₀ : ℝ) (ξ : Fin m → ℝ) (i : ℕ) : ℝ :=
  if _ : i = 0 then x₀ else if h1 : i - 1 < m then ξ ⟨i - 1, h1⟩ else y₀

@[simp] theorem rawPath1D_zero (m : ℕ) (x₀ y₀ : ℝ) (ξ : Fin m → ℝ) :
    rawPath1D m x₀ y₀ ξ 0 = x₀ := by
  simp [rawPath1D]

@[simp] theorem rawPath1D_last (m : ℕ) (x₀ y₀ : ℝ) (ξ : Fin m → ℝ) :
    rawPath1D m x₀ y₀ ξ (m + 1) = y₀ := by
  simp [rawPath1D]

theorem rawPath1D_succ {m : ℕ} (x₀ y₀ : ℝ) (ξ : Fin m → ℝ) (j : Fin m) :
    rawPath1D m x₀ y₀ ξ (j.1 + 1) = ξ j := by
  simp [rawPath1D, j.isLt]

@[fun_prop] theorem measurable_rawPath1D (m : ℕ) (x₀ y₀ : ℝ) (i : ℕ) :
    Measurable (fun ξ : Fin m → ℝ ↦ rawPath1D m x₀ y₀ ξ i) := by
  dsimp only [rawPath1D]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
  · exact measurable_const

/-- **1D Gaussian bridge factorization**: for any measurable nonnegative functional `F` on `m`
intermediate points, integrating `F` against the `(m + 1)`-step Gaussian transition product with
variance `σ² / (m + 1)` factors into the 1-step total variance `N(0, σ²)` density at `y₀ - x₀`
times the expectation of `F` along the zero-sum Brownian bridge path driven by `u ~ N(0, I_{m+1})`.
-/
theorem lintegral_gaussian1D_bridge (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (x₀ y₀ : ℝ)
    {F : (Fin m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ : Fin m → ℝ, F ξ *
        ∏ k : Fin (m + 1), ENNReal.ofReal
          (gaussianPDFReal 0 ⟨σ ^ 2 / ((m + 1 : ℕ) : ℝ), by positivity⟩
            (rawPath1D m x₀ y₀ ξ (k.1 + 1) - rawPath1D m x₀ y₀ ξ k.1)) ∂volume) =
      ENNReal.ofReal (gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y₀ - x₀)) *
        ∫⁻ u : Fin (m + 1) → ℝ,
          F (fun j : Fin m ↦
            bridgePath1D m x₀ y₀ (bridgeLin1DInv m σ u) (j.1 + 1))
          ∂(Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) := by
  set vstep : ℝ≥0 := ⟨σ ^ 2 / ((m + 1 : ℕ) : ℝ), by positivity⟩
  set vtot : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let c : Fin m → ℝ := fun j ↦
    (1 - ((j.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * x₀ +
      (((j.1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * y₀
  have hshift_mp : MeasurePreserving (fun ξ : Fin m → ℝ ↦ ξ + c) volume volume :=
    measurePreserving_add_right volume c
  let stepProd : (Fin m → ℝ) → ℝ := fun ξ ↦
    ∏ k : Fin (m + 1), gaussianPDFReal 0 vstep
      (rawPath1D m x₀ y₀ ξ (k.1 + 1) - rawPath1D m x₀ y₀ ξ k.1)
  have hprod_ofReal : ∀ ξ : Fin m → ℝ,
      (∏ k : Fin (m + 1), ENNReal.ofReal
        (gaussianPDFReal 0 vstep
          (rawPath1D m x₀ y₀ ξ (k.1 + 1) - rawPath1D m x₀ y₀ ξ k.1))) =
      ENNReal.ofReal (stepProd ξ) := fun ξ ↦ by
    exact (ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ gaussianPDFReal_nonneg _ _ _)).symm
  simp_rw [hprod_ofReal]
  have hz_one : (1 : ℝ≥0∞) = ∫⁻ z : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 z) ∂volume :=
    (lintegral_gaussianPDFReal_eq_one 0 one_ne_zero).symm
  have hinsert_z :
      (∫⁻ ξ : Fin m → ℝ, F ξ * ENNReal.ofReal (stepProd ξ) ∂volume) =
      ∫⁻ z : ℝ, ∫⁻ ξ : Fin m → ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 1 z) * (F ξ * ENNReal.ofReal (stepProd ξ))
          ∂volume ∂volume := by
    have hconst : (1 : ℝ≥0∞) * ∫⁻ ξ : Fin m → ℝ, F ξ * ENNReal.ofReal (stepProd ξ) ∂volume =
        ∫⁻ z : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 z) *
          ∫⁻ ξ : Fin m → ℝ, F ξ * ENNReal.ofReal (stepProd ξ) ∂volume ∂volume := by
      rw [hz_one, ← lintegral_mul_const _ (by fun_prop)]
    rw [← one_mul (∫⁻ ξ, _), hconst]
    refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [lintegral_const_mul _ (by fun_prop)]
  rw [hinsert_z]
  have hshift_in : ∀ z : ℝ,
      (∫⁻ ξ : Fin m → ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 1 z) * (F ξ * ENNReal.ofReal (stepProd ξ)) ∂volume) =
      ∫⁻ η : Fin m → ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 1 z) * (F (η + c) * ENNReal.ofReal (stepProd (η + c)))
          ∂volume := fun z ↦
    (hshift_mp.lintegral_comp (by fun_prop)).symm
  simp_rw [hshift_in]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hmp_v : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  let H : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun w ↦
    F (fun j : Fin m ↦ bridgePath1D m x₀ y₀ w (j.1 + 1)) *
      ENNReal.ofReal (gaussianPDFReal 0 1 (w 0) *
        ∏ k : Fin (m + 1), gaussianPDFReal 0 vstep
          (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1))
  have hH_meas : Measurable H := by fun_prop
  have hjoin :
      (∫⁻ z : ℝ, ∫⁻ η : Fin m → ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 1 z) *
          (F (η + c) * ENNReal.ofReal (stepProd (η + c))) ∂volume ∂volume) =
      ∫⁻ w : Fin (m + 1) → ℝ, H w ∂volume := by
    have hmatch : ∀ z : ℝ, ∀ η : Fin m → ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 1 z) *
          (F (η + c) * ENNReal.ofReal (stepProd (η + c))) = H (e (z, η)) := by
      intro z η
      have hw0 : e (z, η) 0 = z := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hpath : ∀ i : ℕ, i ≤ m + 1 →
          bridgePath1D m x₀ y₀ (e (z, η)) i = rawPath1D m x₀ y₀ (η + c) i := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · simp [bridgePath1D_zero, rawPath1D_zero]
        · rcases eq_or_lt_of_le hi with rfl | hi_lt
          · simp [bridgePath1D_last, rawPath1D_last]
          · have hi_le : i ≤ m := Nat.lt_succ_iff.mp hi_lt
            have hm_lt : i - 1 < m := by omega
            have hcons : e (z, η) ⟨i, by omega⟩ = η ⟨i - 1, hm_lt⟩ := by
              obtain ⟨k, hk⟩ : ∃ k : ℕ, i = k + 1 := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
              have hk_lt : k < m := by omega
              have hfin : (⟨i, by omega⟩ : Fin (m + 1)) = (⟨k, hk_lt⟩ : Fin m).succ := by
                ext; simp [hk]
              have he_cons : e (z, η) = Fin.cons z η := by
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              rw [hfin, he_cons, Fin.cons_succ]
              exact congrArg η (Fin.ext (by simp [hk]))
            rw [bridgePath1D_pos _ _ _ hi_pos hi_le, hcons]
            unfold rawPath1D
            simp only [hi_pos.ne', ↓reduceDIte, hm_lt, Pi.add_apply, c]
            have hidx : (⟨i - 1, hm_lt⟩ : Fin m).1 + 1 = i := by dsimp; omega
            rw [hidx]
            ring
      have hj : (fun j : Fin m ↦ bridgePath1D m x₀ y₀ (e (z, η)) (j.1 + 1)) = η + c := by
        ext j
        rw [hpath (j.1 + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt j.isLt)), rawPath1D_succ]
      have hsp : stepProd (η + c) =
          ∏ k : Fin (m + 1), gaussianPDFReal 0 vstep
            (bridgePath1D m x₀ y₀ (e (z, η)) (k.1 + 1) -
              bridgePath1D m x₀ y₀ (e (z, η)) k.1) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [hpath (k.1 + 1) k.isLt, hpath k.1 k.isLt.le]
      dsimp only [H]
      rw [hw0, hj, ← hsp, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      ring
    simp_rw [hmatch]
    symm
    rw [← hmp_v.lintegral_comp_emb e.measurableEmbedding,
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ H (e p)) (hH_meas.comp e.measurable).aemeasurable]
  rw [hjoin]
  let G : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun u ↦ H (bridgeLin1DInv m σ u)
  have hG_meas : Measurable G := hH_meas.comp (measurable_bridgeLin1DInv m σ)
  have hmap : Measure.map (bridgeLin1D m σ) (volume : Measure (Fin (m + 1) → ℝ)) =
      ENNReal.ofReal |(LinearMap.det (bridgeLin1D m σ))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (det_bridgeLin1D_ne_zero m hσ) volume
  have hcov : ∫⁻ w : Fin (m + 1) → ℝ, H w ∂volume =
      ∫⁻ u : Fin (m + 1) → ℝ,
        ENNReal.ofReal |(LinearMap.det (bridgeLin1D m σ))⁻¹| * G u ∂volume := by
    have hH_eq : ∀ w : Fin (m + 1) → ℝ, H w = G (bridgeLin1D m σ w) := fun w ↦ by
      dsimp only [G]
      rw [bridgeLin1D_inv_left m hσ w]
    simp_rw [hH_eq]
    rw [← lintegral_map hG_meas (bridgeLin1D m σ).continuous_of_finiteDimensional.measurable,
      hmap, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hG_meas]
  rw [hcov]
  have hintegrand : ∀ u : Fin (m + 1) → ℝ,
      ENNReal.ofReal |(LinearMap.det (bridgeLin1D m σ))⁻¹| * G u =
      ENNReal.ofReal (gaussianPDFReal 0 vtot (y₀ - x₀)) *
        (F (fun j : Fin m ↦ bridgePath1D m x₀ y₀ (bridgeLin1DInv m σ u) (j.1 + 1)) *
          ∏ k : Fin (m + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (u k))) := by
    intro u
    set w := bridgeLin1DInv m σ u
    have hu_eq : bridgeLin1D m σ w = u := bridgeLin1D_inv_right m hσ u
    have hexp_sum :
        Real.exp (-(w 0) ^ 2 / 2) *
          ∏ k : Fin (m + 1), Real.exp
            (-(bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 /
              (2 * (σ ^ 2 / ((m + 1 : ℕ) : ℝ)))) =
        Real.exp (-(y₀ - x₀) ^ 2 / (2 * σ ^ 2)) *
          ∏ k : Fin (m + 1), Real.exp (-(u k) ^ 2 / 2) := by
      have hterm1 : ∀ k : Fin (m + 1),
          -(bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 /
            (2 * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))) =
          (-1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) / σ ^ 2 *
            (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2) := fun k ↦ by
        field_simp [hσ, hN0]
      simp_rw [hterm1, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
      have hlhs : -(w 0) ^ 2 / 2 +
          (-1 / 2) * (((m + 1 : ℕ) : ℝ) / σ ^ 2 *
            ∑ k : Fin (m + 1),
              (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2) =
          (-1 / 2) * ((w 0) ^ 2 + (((m + 1 : ℕ) : ℝ) / σ ^ 2) *
            ∑ k : Fin (m + 1),
              (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2) := by ring
      have hrhs : -(y₀ - x₀) ^ 2 / (2 * σ ^ 2) +
          ∑ k : Fin (m + 1), -(u k) ^ 2 / 2 =
          (-1 / 2) * ((y₀ - x₀) ^ 2 / σ ^ 2 + ∑ k : Fin (m + 1), (u k) ^ 2) := by
        rw [Finset.sum_congr rfl (fun k _ ↦ show -(u k) ^ 2 / 2 = (-1 / 2) * (u k) ^ 2 by ring),
          ← Finset.mul_sum]
        ring
      rw [hlhs, hrhs, bridgeSumSq_eq m hσ x₀ y₀ w, hu_eq]
    have hpref :
        |(LinearMap.det (bridgeLin1D m σ))⁻¹| *
          ((Real.sqrt (2 * π * 1))⁻¹ *
            ((Real.sqrt (2 * π * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))))⁻¹) ^ (m + 1)) =
        (Real.sqrt (2 * π * σ ^ 2))⁻¹ * ((Real.sqrt (2 * π * 1))⁻¹) ^ (m + 1) := by
      rw [abs_inv, abs_det_bridgeLin1D m σ]
      have hσ_abs : 0 < |σ| := abs_pos.mpr hσ
      have hrt2pi : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
      have hrt_step : Real.sqrt (2 * π * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))) =
          Real.sqrt (2 * π) * |σ| / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq_eq_abs]
        ring
      have hrt_tot : Real.sqrt (2 * π * σ ^ 2) = Real.sqrt (2 * π) * |σ| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
      rw [mul_one, hrt_step, hrt_tot, inv_div, div_pow, div_pow, mul_pow, inv_pow]
      simp_rw [pow_succ]
      field_simp [hs.ne', hσ_abs.ne', hrt2pi.ne']
    have hreal_eq :
        |(LinearMap.det (bridgeLin1D m σ))⁻¹| *
          (gaussianPDFReal 0 1 (w 0) *
            ∏ k : Fin (m + 1), gaussianPDFReal 0 vstep
              (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1)) =
        gaussianPDFReal 0 vtot (y₀ - x₀) *
          ∏ k : Fin (m + 1), gaussianPDFReal 0 1 (u k) := by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, vstep, vtot]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      calc |(LinearMap.det (bridgeLin1D m σ))⁻¹| *
            ((Real.sqrt (2 * π * 1))⁻¹ * Real.exp (-(w 0) ^ 2 / (2 * 1)) *
              (((Real.sqrt (2 * π * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))))⁻¹) ^ (m + 1) *
                ∏ k : Fin (m + 1), Real.exp
                  (-(bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 /
                    (2 * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))))))
          = (|(LinearMap.det (bridgeLin1D m σ))⁻¹| *
              ((Real.sqrt (2 * π * 1))⁻¹ *
                ((Real.sqrt (2 * π * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))))⁻¹) ^ (m + 1))) *
              (Real.exp (-(w 0) ^ 2 / 2) *
                ∏ k : Fin (m + 1), Real.exp
                  (-(bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 /
                    (2 * (σ ^ 2 / ((m + 1 : ℕ) : ℝ))))) := by
            simp only [mul_one]; ring
        _ = ((Real.sqrt (2 * π * σ ^ 2))⁻¹ * ((Real.sqrt (2 * π * 1))⁻¹) ^ (m + 1)) *
              (Real.exp (-(y₀ - x₀) ^ 2 / (2 * σ ^ 2)) *
                ∏ k : Fin (m + 1), Real.exp (-(u k) ^ 2 / 2)) := by
            rw [hpref, hexp_sum]
        _ = (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(y₀ - x₀) ^ 2 / (2 * σ ^ 2)) *
              (((Real.sqrt (2 * π * 1))⁻¹) ^ (m + 1) *
                ∏ k : Fin (m + 1), Real.exp (-(u k) ^ 2 / (2 * 1))) := by
            simp only [mul_one]; ring
    dsimp only [G, H]
    rw [mul_left_comm (ENNReal.ofReal |(LinearMap.det (bridgeLin1D m σ))⁻¹|) (F _) _,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    change F (fun j ↦ bridgePath1D m x₀ y₀ w (j.1 + 1)) *
        ENNReal.ofReal (|(LinearMap.det (bridgeLin1D m σ))⁻¹| *
          (gaussianPDFReal 0 1 (w 0) *
            ∏ k : Fin (m + 1), gaussianPDFReal 0 vstep
              (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1))) = _
    rw [hreal_eq, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ gaussianPDFReal_nonneg _ _ _)]
    ring
  simp_rw [hintegrand]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_pi_gaussianReal_zero_one (m + 1) (by fun_prop)]

/-- **2D Gaussian bridge factorization**: applies `lintegral_gaussian1D_bridge` independently to
both coordinates `(0, 1)` of `Fin 2 → ℝ`. -/
theorem lintegral_gaussian2D_bridge (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (x₀ y₀ : Fin 2 → ℝ)
    {F : (Fin m → Fin 2 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ : Fin m → Fin 2 → ℝ, F ξ *
        ∏ k : Fin (m + 1), ∏ c : Fin 2, ENNReal.ofReal
          (gaussianPDFReal 0 ⟨σ ^ 2 / ((m + 1 : ℕ) : ℝ), by positivity⟩
            (rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) (k.1 + 1) -
              rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) k.1)) ∂volume) =
      ENNReal.ofReal
          (gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y₀ 0 - x₀ 0) *
            gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y₀ 1 - x₀ 1)) *
        ∫⁻ u : Fin 2 → Fin (m + 1) → ℝ,
          F (fun j : Fin m ↦ fun c : Fin 2 ↦
            bridgePath1D m (x₀ c) (y₀ c) (bridgeLin1DInv m σ (u c)) (j.1 + 1))
          ∂(Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) := by
  set vstep : ℝ≥0 := ⟨σ ^ 2 / ((m + 1 : ℕ) : ℝ), by positivity⟩
  set vtot : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let e12 : (Fin m → Fin 2 → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin m → ℝ)) :=
    { toFun := fun ξ ↦ (fun j ↦ ξ j 0, fun j ↦ ξ j 1)
      invFun := fun p j c ↦ if c = 0 then p.1 j else p.2 j
      left_inv := fun ξ ↦ by ext j c; fin_cases c <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      measurable_toFun := (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply 0).comp
        (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply 1).comp (measurable_pi_apply j))
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦ by
        fin_cases c <;> [exact (measurable_pi_apply j).comp measurable_fst;
          exact (measurable_pi_apply j).comp measurable_snd] }
  let e12_aux : (Fin m → Fin 2 → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin m → ℝ)) :=
    (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin m)) MeasurableEquiv.finTwoArrow).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m))
  have he12_1 := volume_preserving_arrowCongr' (Equiv.refl (Fin m))
    (@MeasurableEquiv.finTwoArrow ℝ _) (volume_preserving_finTwoArrow ℝ)
  have he12_2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
  have he12_aux_mp : MeasurePreserving e12_aux volume (volume.prod volume) := he12_2.comp he12_1
  have he12_eq : (e12 : (Fin m → Fin 2 → ℝ) → (Fin m → ℝ) × (Fin m → ℝ)) = e12_aux := by
    ext ξ <;> rfl
  have he12_mp : MeasurePreserving e12 volume (volume.prod volume) :=
    ⟨e12.measurable, by rw [he12_eq]; exact he12_aux_mp.map_eq⟩
  let K0 : (Fin m → ℝ) → ℝ≥0∞ := fun ξ₀ ↦
    ∏ k : Fin (m + 1), ENNReal.ofReal
      (gaussianPDFReal 0 vstep (rawPath1D m (x₀ 0) (y₀ 0) ξ₀ (k.1 + 1) -
        rawPath1D m (x₀ 0) (y₀ 0) ξ₀ k.1))
  let K1 : (Fin m → ℝ) → ℝ≥0∞ := fun ξ₁ ↦
    ∏ k : Fin (m + 1), ENNReal.ofReal
      (gaussianPDFReal 0 vstep (rawPath1D m (x₀ 1) (y₀ 1) ξ₁ (k.1 + 1) -
        rawPath1D m (x₀ 1) (y₀ 1) ξ₁ k.1))
  have hK0_meas : Measurable K0 := by fun_prop
  have hK1_meas : Measurable K1 := by fun_prop
  have hsplit_prod : ∀ ξ : Fin m → Fin 2 → ℝ,
      (∏ k : Fin (m + 1), ∏ c : Fin 2, ENNReal.ofReal
        (gaussianPDFReal 0 vstep
          (rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) (k.1 + 1) -
            rawPath1D m (x₀ c) (y₀ c) (fun j ↦ ξ j c) k.1))) =
      K0 (e12 ξ).1 * K1 (e12 ξ).2 := fun ξ ↦ by
    simp_rw [Fin.prod_univ_two, Finset.prod_mul_distrib]
    rfl
  rw [← he12_mp.symm.lintegral_comp_emb e12.symm.measurableEmbedding]
  have hrew1 : ∀ p : (Fin m → ℝ) × (Fin m → ℝ),
      F (e12.symm p) *
        (∏ k : Fin (m + 1), ∏ c : Fin 2, ENNReal.ofReal
          (gaussianPDFReal 0 vstep
            (rawPath1D m (x₀ c) (y₀ c) (fun j ↦ e12.symm p j c) (k.1 + 1) -
              rawPath1D m (x₀ c) (y₀ c) (fun j ↦ e12.symm p j c) k.1))) =
      K0 p.1 * (F (e12.symm p) * K1 p.2) := fun p ↦ by
    rw [hsplit_prod (e12.symm p), e12.apply_symm_apply p]
    ring
  simp_rw [hrew1]
  rw [lintegral_prod _ (by fun_prop)]
  let B0 : (Fin (m + 1) → ℝ) → Fin m → ℝ := fun u₀ j ↦
    bridgePath1D m (x₀ 0) (y₀ 0) (bridgeLin1DInv m σ u₀) (j.1 + 1)
  let B1 : (Fin (m + 1) → ℝ) → Fin m → ℝ := fun u₁ j ↦
    bridgePath1D m (x₀ 1) (y₀ 1) (bridgeLin1DInv m σ u₁) (j.1 + 1)
  have hB0_meas : Measurable B0 := by fun_prop
  have hB1_meas : Measurable B1 := by fun_prop
  let μ1 := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  have hinner : ∀ ξ₀ : Fin m → ℝ,
      (∫⁻ ξ₁ : Fin m → ℝ, K0 ξ₀ * (F (e12.symm (ξ₀, ξ₁)) * K1 ξ₁) ∂volume) =
      ENNReal.ofReal (gaussianPDFReal 0 vtot (y₀ 1 - x₀ 1)) *
        (K0 ξ₀ * ∫⁻ u₁ : Fin (m + 1) → ℝ, F (e12.symm (ξ₀, B1 u₁)) ∂μ1) := fun ξ₀ ↦ by
    rw [lintegral_const_mul _ (by fun_prop)]
    have hF1_meas : Measurable (fun ξ₁ : Fin m → ℝ ↦ F (e12.symm (ξ₀, ξ₁))) :=
      hF.comp (e12.symm.measurable.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_gaussian1D_bridge m hσ (x₀ 1) (y₀ 1) hF1_meas]
    ring
  simp_rw [hinner]
  have hK0_inner_meas : Measurable (fun ξ₀ : Fin m → ℝ ↦
      K0 ξ₀ * ∫⁻ u₁ : Fin (m + 1) → ℝ, F (e12.symm (ξ₀, B1 u₁)) ∂μ1) :=
    hK0_meas.mul ((hF.comp (e12.symm.measurable.comp (measurable_fst.prodMk
      (hB1_meas.comp measurable_snd)))).lintegral_prod_right')
  rw [lintegral_const_mul _ hK0_inner_meas]
  have hswap_integrand : ∀ (ξ₀ : Fin m → ℝ),
      K0 ξ₀ * ∫⁻ u₁ : Fin (m + 1) → ℝ, F (e12.symm (ξ₀, B1 u₁)) ∂μ1 =
      ∫⁻ u₁ : Fin (m + 1) → ℝ, F (e12.symm (ξ₀, B1 u₁)) * K0 ξ₀ ∂μ1 := fun ξ₀ ↦ by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
    ring
  simp_rw [hswap_integrand]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have houter : ∀ u₁ : Fin (m + 1) → ℝ,
      (∫⁻ ξ₀ : Fin m → ℝ, F (e12.symm (ξ₀, B1 u₁)) * K0 ξ₀ ∂volume) =
      ENNReal.ofReal (gaussianPDFReal 0 vtot (y₀ 0 - x₀ 0)) *
        ∫⁻ u₀ : Fin (m + 1) → ℝ, F (e12.symm (B0 u₀, B1 u₁)) ∂μ1 := fun u₁ ↦
    lintegral_gaussian1D_bridge m hσ (x₀ 0) (y₀ 0)
      (hF.comp (e12.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  simp_rw [houter]
  have hB01_inner_meas : Measurable (fun u₁ : Fin (m + 1) → ℝ ↦
      ∫⁻ u₀ : Fin (m + 1) → ℝ, F (e12.symm (B0 u₀, B1 u₁)) ∂μ1) :=
    (hF.comp (e12.symm.measurable.comp ((hB0_meas.comp measurable_snd).prodMk
      (hB1_meas.comp measurable_fst)))).lintegral_prod_right'
  rw [lintegral_const_mul _ hB01_inner_meas]
  have hfin2 : MeasurePreserving (MeasurableEquiv.finTwoArrow :
      (Fin 2 → Fin (m + 1) → ℝ) ≃ᵐ ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))
      (Measure.pi fun _ : Fin 2 ↦ μ1) (μ1.prod μ1) :=
    measurePreserving_finTwoArrow μ1
  have hrhs :
      (∫⁻ u₁ : Fin (m + 1) → ℝ, ∫⁻ u₀ : Fin (m + 1) → ℝ, F (e12.symm (B0 u₀, B1 u₁)) ∂μ1 ∂μ1) =
      ∫⁻ u : Fin 2 → Fin (m + 1) → ℝ,
        F (fun j : Fin m ↦ fun c : Fin 2 ↦
          bridgePath1D m (x₀ c) (y₀ c) (bridgeLin1DInv m σ (u c)) (j.1 + 1))
        ∂(Measure.pi fun _ : Fin 2 ↦ μ1) := by
    have hmatch : ∀ u : Fin 2 → Fin (m + 1) → ℝ,
        (fun j : Fin m ↦ fun c : Fin 2 ↦
          bridgePath1D m (x₀ c) (y₀ c) (bridgeLin1DInv m σ (u c)) (j.1 + 1)) =
        e12.symm (B0 (u 0), B1 (u 1)) := fun u ↦ by
      ext j c
      fin_cases c <;> rfl
    simp_rw [hmatch]
    symm
    calc (∫⁻ u : Fin 2 → Fin (m + 1) → ℝ,
            F (e12.symm (B0 (u 0), B1 (u 1))) ∂(Measure.pi fun _ : Fin 2 ↦ μ1))
        = ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
            F (e12.symm (B0 p.1, B1 p.2)) ∂(μ1.prod μ1) := by
          simpa [MeasurableEquiv.finTwoArrow] using
            (hfin2.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
              (f := fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
                F (e12.symm (B0 p.1, B1 p.2))))
      _ = ∫⁻ u₀ : Fin (m + 1) → ℝ, ∫⁻ u₁ : Fin (m + 1) → ℝ,
            F (e12.symm (B0 u₀, B1 u₁)) ∂μ1 ∂μ1 :=
          lintegral_prod _ (by fun_prop)
      _ = ∫⁻ u₁ : Fin (m + 1) → ℝ, ∫⁻ u₀ : Fin (m + 1) → ℝ,
            F (e12.symm (B0 u₀, B1 u₁)) ∂μ1 ∂μ1 :=
          lintegral_lintegral_swap (by fun_prop)
  rw [hrhs, ← mul_assoc, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  ring

end BridgeIntegral

end Papers.arxiv_2106_00953
