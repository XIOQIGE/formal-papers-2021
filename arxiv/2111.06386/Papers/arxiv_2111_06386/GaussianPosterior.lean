module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_06386.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2111_06386.GaussianLemmas
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian Convolution, Coordinate Projection, and Posterior Conditioning

Formalizes reusable measure-preserving, convolution, sub-finset coordinate projection, and
non-negative-variance Gaussian posterior conditioning lemmas for `heteroGaussian` and
`iidGaussian`, together with monotonicity properties of `residualAdvVar` and `overlayNextLevel`,
used across Code Modifications 1 and 2 in Graves, Beemer, Kliewer, Kosut, and Yu,
*"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.measurePreserving_integral`, `measurePreserving_measureReal`.
- `Papers.arxiv_2111_06386.gaussianReal_conv_gaussianReal`,
  `heteroGaussian_conv_heteroGaussian`, `heteroGaussian_prod_add_shift_map`.
- `Papers.arxiv_2111_06386.heteroGaussian_subFinset_measureReal`,
  `heteroGaussian_subFinset_sum_sq_measureReal`, `heteroGaussian_subFinset_sum_sq_zero_measureReal`.
- `Papers.arxiv_2111_06386.pi_gaussianReal_shift`, `integral_pi_gaussianReal_shift`,
  `integrable_of_bounded_meas'`, `abs_integral_le_of_abs_le'`,
  `heteroGaussian_posterior_integral_nonneg`, `heteroGaussian_prod_posterior_le_sup`.
- `Papers.arxiv_2111_06386.residualAdvVar_mono`, `overlayNextLevel_mem_and_gt`,
  `overlayNextLevel_le_of_mem_of_lt`.

## Source correspondence

In `main.tex`:
- Appendix `app:1stcode` (lines 2063–2124) and Appendix `app:2ndcode` (lines 2231–2242): Gaussian
  posterior conditioning and level-set monotonicity helpers shared by Theorems `thm:1stcode` and
  `thm:2ndcode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Measure-preserving integral and measure pushforward helpers -/

/-- Pullback identity for integrals along a measure-preserving map. -/
theorem measurePreserving_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂ν = ∫ x, g (f x) ∂μ := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Pullback identity for real-valued measures along a measure-preserving map. -/
theorem measurePreserving_measureReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hf : MeasurePreserving f μ ν)
    {s : Set β} (hs : MeasurableSet s) :
    ν.real s = μ.real (f ⁻¹' s) := by
  rw [← hf.map_eq, map_measureReal_apply hf.measurable hs]

/-! ### 2. Gaussian convolution identities -/

/-- Convolution of two 1D real Gaussian measures adds their means and variances. -/
theorem gaussianReal_conv_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    (gaussianReal μ₁ v₁) ∗ (gaussianReal μ₂ v₂) = gaussianReal (μ₁ + μ₂) (v₁ + v₂) := by
  apply Measure.ext_of_charFun; ext u
  rw [charFun_conv, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1; simp only [Complex.ofReal_add, NNReal.coe_add]; ring

/-- Convolution of two independent centered heterogeneous Gaussian vectors with non-negative
coordinate variances adds the variance vectors coordinatewise. -/
theorem heteroGaussian_conv_heteroGaussian {n : ℕ} {ρ₁ ρ₂ : Fin n → ℝ}
    (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hρ₂ : ∀ i, 0 ≤ ρ₂ i) :
    (heteroGaussian ρ₁) ∗ (heteroGaussian ρ₂) = heteroGaussian (fun i ↦ ρ₁ i + ρ₂ i) := by
  rw [heteroGaussian_def (fun i ↦ ρ₁ i + ρ₂ i), ← charFun_eq_pi_iff]
  intro t
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → WithLp 2 (Fin n → ℝ)) :=
    WithLp.measurable_toLp 2 (Fin n → ℝ)
  have hmap : ((heteroGaussian ρ₁) ∗ (heteroGaussian ρ₂)).map (WithLp.toLp 2) =
      ((heteroGaussian ρ₁).map (WithLp.toLp 2)) ∗
        ((heteroGaussian ρ₂).map (WithLp.toLp 2)) := by
    rw [Measure.conv, Measure.conv,
      Measure.map_prod_map (heteroGaussian ρ₁) (heteroGaussian ρ₂) htoLp htoLp,
      Measure.map_map htoLp (by fun_prop),
      Measure.map_map (by fun_prop) (htoLp.prodMap htoLp)]
    rfl
  rw [hmap, charFun_conv, heteroGaussian_def, heteroGaussian_def, charFun_pi, charFun_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← charFun_conv, gaussianReal_conv_gaussianReal, zero_add,
    Real.toNNReal_add (hρ₁ i) (hρ₂ i)]

/-- Adding two independent centered heterogeneous Gaussian vectors and a deterministic shift vector
`c` has the law of the summed-variance `heteroGaussian` shifted by `c`. -/
theorem heteroGaussian_prod_add_shift_map {n : ℕ} {ρ₁ ρ₂ : Fin n → ℝ}
    (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hρ₂ : ∀ i, 0 ≤ ρ₂ i) (c : Fin n → ℝ) :
    ((heteroGaussian ρ₁).prod (heteroGaussian ρ₂)).map (fun p i ↦ p.1 i + p.2 i + c i) =
      (heteroGaussian fun i ↦ ρ₁ i + ρ₂ i).map (fun g i ↦ g i + c i) := by
  rw [← heteroGaussian_conv_heteroGaussian hρ₁ hρ₂, Measure.conv,
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-! ### 3. Coordinate-subset projections for heterogeneous Gaussian vectors -/

private def piReindexEquiv {ι ι' : Type*} (e : ι' ≃ ι) : (ι' → ℝ) ≃ᵐ (ι → ℝ) where
  toFun x i := x (e.symm i)
  invFun y j := y (e j)
  left_inv x := funext fun j ↦ by simp
  right_inv y := funext fun i ↦ by simp
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)

private lemma measurePreserving_piReindexEquiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (μ : ι' → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (piReindexEquiv e) (Measure.pi μ) (Measure.pi fun i ↦ μ (e.symm i)) := by
  refine ⟨(piReindexEquiv e).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [(MeasurableEquiv.measurableEmbedding (piReindexEquiv e)).map_apply]
  have hpre : (piReindexEquiv e) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun j ↦ s (e j)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h j ↦ by simpa [piReindexEquiv] using h (e j),
      fun h i ↦ by simpa [piReindexEquiv] using h (e.symm i)⟩
  rw [hpre, Measure.pi_pi]
  exact (Finset.prod_congr rfl fun j _ ↦ by simp).trans
    (e.prod_comp fun i ↦ μ (e.symm i) (s i))

private def piSumEquivProd {α β : Type*} : (α ⊕ β → ℝ) ≃ᵐ (α → ℝ) × (β → ℝ) where
  toFun f := (fun a ↦ f (Sum.inl a), fun b ↦ f (Sum.inr b))
  invFun p := Sum.elim p.1 p.2
  left_inv f := funext fun x ↦ by cases x <;> rfl
  right_inv p := by cases p; rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (Sum.inr b))
  measurable_invFun := measurable_pi_iff.mpr fun x ↦ by
    cases x with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd

private lemma measurePreserving_piSumEquivProd_symm {α β : Type*} [Fintype α] [Fintype β]
    (μ : α ⊕ β → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] :
    MeasurePreserving piSumEquivProd.symm
      ((Measure.pi fun a ↦ μ (Sum.inl a)).prod (Measure.pi fun b ↦ μ (Sum.inr b)))
      (Measure.pi μ) := by
  refine ⟨piSumEquivProd.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [(MeasurableEquiv.measurableEmbedding piSumEquivProd.symm).map_apply]
  have hpre : piSumEquivProd.symm ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ fun a ↦ s (Sum.inl a)) ×ˢ (Set.pi Set.univ fun b ↦ s (Sum.inr b)) := by
    ext ⟨x, y⟩; simp [piSumEquivProd, Sum.forall]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]

/-- Restricting a `heteroGaussian` event to the coordinates in a `Finset I` of cardinality `ℓ`
yields the corresponding event on `Fin ℓ → ℝ`. -/
theorem heteroGaussian_subFinset_measureReal {n ℓ : ℕ} (I : Finset (Fin n))
    (hI : I.card = ℓ) (σ : Fin n → ℝ) (S : Set (Fin ℓ → ℝ)) (hS : MeasurableSet S) :
    let eI : Fin ℓ ≃ I := (I.equivFin.trans (Equiv.cast (congrArg Fin hI))).symm
    (heteroGaussian σ).real {g : Fin n → ℝ | (fun j : Fin ℓ ↦ g (eI j)) ∈ S} =
      (heteroGaussian fun j : Fin ℓ ↦ σ (eI j)).real S := by
  classical
  intro eI
  let eIc : Fin (n - ℓ) ≃ {a : Fin n // a ∉ I} :=
    ((Iᶜ).equivFin.trans (Equiv.cast (congrArg Fin (by
      rw [Finset.card_compl, Fintype.card_fin, hI])))).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let eSplit : Fin ℓ ⊕ Fin (n - ℓ) ≃ Fin n :=
    (Equiv.sumCongr eI eIc).trans (Equiv.sumCompl (· ∈ I))
  let ψ : (Fin ℓ → ℝ) × (Fin (n - ℓ) → ℝ) ≃ᵐ (Fin n → ℝ) :=
    piSumEquivProd.symm.trans (piReindexEquiv eSplit)
  have hmp : MeasurePreserving ψ ((heteroGaussian fun j : Fin ℓ ↦ σ (eI j)).prod
      (heteroGaussian fun j : Fin (n - ℓ) ↦ σ (eSplit (Sum.inr j)))) (heteroGaussian σ) := by
    have h1 := measurePreserving_piSumEquivProd_symm
      (fun u : Fin ℓ ⊕ Fin (n - ℓ) ↦ gaussianReal 0 (σ (eSplit u)).toNNReal)
    have h2 := measurePreserving_piReindexEquiv eSplit
      (fun u : Fin ℓ ⊕ Fin (n - ℓ) ↦ gaussianReal 0 (σ (eSplit u)).toNNReal)
    have heq : (Measure.pi fun i : Fin n ↦ gaussianReal 0 (σ (eSplit (eSplit.symm i))).toNNReal) =
        heteroGaussian σ := by rw [heteroGaussian_def]; simp only [Equiv.apply_symm_apply]
    rw [heteroGaussian_def, heteroGaussian_def]; exact heq ▸ h2.comp h1
  have hS_pre : MeasurableSet {g : Fin n → ℝ | (fun j : Fin ℓ ↦ g (eI j)) ∈ S} :=
    hS.preimage (by fun_prop)
  rw [measurePreserving_measureReal hmp hS_pre]
  have hpre : ψ ⁻¹' {g : Fin n → ℝ | (fun j : Fin ℓ ↦ g (eI j)) ∈ S} = S ×ˢ Set.univ := by
    ext ⟨g₁, g₂⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    have heval (j : Fin ℓ) : ψ (g₁, g₂) (eI j) = g₁ j := by
      have heq : eSplit (Sum.inl j) = (eI j).1 := rfl
      rw [← heq]; simp [ψ, piReindexEquiv, piSumEquivProd]
    simp_rw [heval]
  rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one]; rfl

/-- Reduction of a shifted quadratic-form event on a `Finset I` of cardinality `ℓ` under
`heteroGaussian σ` to the `Fin ℓ → ℝ` heterogeneous Gaussian. -/
theorem heteroGaussian_subFinset_sum_sq_measureReal {n ℓ : ℕ} (I : Finset (Fin n))
    (hI : I.card = ℓ) (σ μ : Fin n → ℝ) (c : ℝ) (P : ℝ → ℝ → Prop)
    (hP : MeasurableSet {p : ℝ × ℝ | P p.1 p.2}) :
    let eI : Fin ℓ ≃ I := (I.equivFin.trans (Equiv.cast (congrArg Fin hI))).symm
    (heteroGaussian σ).real {g : Fin n → ℝ | P (∑ i ∈ I, (g i + μ i) ^ 2) c} =
      (heteroGaussian fun j : Fin ℓ ↦ σ (eI j)).real
        {g₁ : Fin ℓ → ℝ | P (∑ j : Fin ℓ, (g₁ j + μ (eI j)) ^ 2) c} := by
  intro eI
  have hev : {g : Fin n → ℝ | P (∑ i ∈ I, (g i + μ i) ^ 2) c} =
      {g : Fin n → ℝ | (fun j : Fin ℓ ↦ g (eI j)) ∈
        {g₁ : Fin ℓ → ℝ | P (∑ j : Fin ℓ, (g₁ j + μ (eI j)) ^ 2) c}} := by
    ext g; simp only [mem_ofPred_eq]
    rw [← Finset.sum_coe_sort I (fun i ↦ (g i + μ i) ^ 2),
      ← Equiv.sum_comp eI (fun x : I ↦ (g x.1 + μ x.1) ^ 2)]
  rw [hev]
  exact heteroGaussian_subFinset_measureReal I hI σ _
    (hP.preimage ((by fun_prop : Measurable fun g₁ : Fin ℓ → ℝ ↦
      ∑ j : Fin ℓ, (g₁ j + μ (eI j)) ^ 2).prodMk measurable_const))

/-- Reduction of a centered quadratic-form event on a `Finset I` of cardinality `ℓ` under
`heteroGaussian σ` to `Fin ℓ → ℝ`. -/
theorem heteroGaussian_subFinset_sum_sq_zero_measureReal {n ℓ : ℕ} (I : Finset (Fin n))
    (hI : I.card = ℓ) (σ : Fin n → ℝ) (c : ℝ) (P : ℝ → ℝ → Prop)
    (hP : MeasurableSet {p : ℝ × ℝ | P p.1 p.2}) :
    let eI : Fin ℓ ≃ I := (I.equivFin.trans (Equiv.cast (congrArg Fin hI))).symm
    (heteroGaussian σ).real {g : Fin n → ℝ | P (∑ i ∈ I, (g i) ^ 2) c} =
      (heteroGaussian fun j : Fin ℓ ↦ σ (eI j)).real
        {g₁ : Fin ℓ → ℝ | P (∑ j : Fin ℓ, (g₁ j) ^ 2) c} := by
  intro eI
  simpa only [Pi.zero_apply, add_zero] using
    heteroGaussian_subFinset_sum_sq_measureReal I hI σ 0 c P hP

/-! ### 4. Shift, bounded measurability, and non-negative Gaussian posterior conditioning -/

/-- A product of shifted 1D Gaussians equals the coordinatewise translation pushforward of the
centered product Gaussian. -/
theorem pi_gaussianReal_shift {m : ℕ} (means : Fin m → ℝ) (vars : Fin m → ℝ≥0) :
    (Measure.pi fun i ↦ gaussianReal (means i) (vars i)) =
      (Measure.pi fun i ↦ gaussianReal 0 (vars i)).map (fun z i ↦ z i + means i) := by
  have h1 (i : Fin m) :
      gaussianReal (means i) (vars i) = (gaussianReal 0 (vars i)).map (· + means i) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hsf (i : Fin m) : SigmaFinite ((gaussianReal 0 (vars i)).map (· + means i)) := by
    rw [← h1 i]; infer_instance
  simp_rw [h1]
  exact (Measure.pi_map_pi (μ := fun i ↦ gaussianReal 0 (vars i))
    (f := fun i z ↦ z + means i) fun _ ↦ (measurable_add_const _).aemeasurable).symm

/-- Change-of-variables formula for integrals against a product of shifted 1D Gaussians. -/
theorem integral_pi_gaussianReal_shift {m : ℕ} (means : Fin m → ℝ) (vars : Fin m → ℝ≥0)
    (f : (Fin m → ℝ) → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂(Measure.pi fun i ↦ gaussianReal (means i) (vars i)) =
      ∫ z, f (fun i ↦ z i + means i) ∂(Measure.pi fun i ↦ gaussianReal 0 (vars i)) := by
  rw [pi_gaussianReal_shift,
    integral_map (measurable_pi_iff.mpr fun _ ↦ (by fun_prop)).aemeasurable
      hf.aestronglyMeasurable]

/-- Every uniformly bounded measurable function on a probability space is integrable. -/
theorem integrable_of_bounded_meas' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bound : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bound ω)

/-- The absolute value of an integral over a probability measure is bounded by any uniform
pointwise bound. -/
theorem abs_integral_le_of_abs_le' {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    |∫ z, f z ∂ν| ≤ C :=
  abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_const C) (ae_of_all _ hf)).trans_eq (by simp))

/-- Gaussian posterior conditioning identity for possibly zero coordinate variances `ρ i ≥ 0`
observed under additive white Gaussian noise of variance `a > 0`. -/
theorem heteroGaussian_posterior_integral_nonneg :
    ∀ (n : ℕ) {ρ : Fin n → ℝ} {a : ℝ}, (∀ i, 0 ≤ ρ i) → (0 < a) →
      ∀ {φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}, Measurable (Function.uncurry φ) →
      ∀ {C : ℝ}, (∀ x z, |φ x z| ≤ C) →
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), φ p.1 (p.1 + p.2)
          ∂((heteroGaussian ρ).prod (iidGaussian n a)) =
        ∫ v : Fin n → ℝ,
          (∫ x : Fin n → ℝ, φ x v
            ∂(Measure.pi fun i ↦
              gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal))
          ∂(heteroGaussian fun i ↦ ρ i + a)
  | 0, ρ, a, _, _, φ, _, _, _ => by
    simp [heteroGaussian_def, iidGaussian_def, Measure.pi_of_empty _ 0, Measure.dirac_prod_dirac]
  | n + 1, ρ, a, hρ, ha, φ, hφ_meas, C, hφ_bound => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp_het (σ : Fin (n + 1) → ℝ) : MeasurePreserving e.symm
        ((gaussianReal 0 (σ 0).toNNReal).prod (heteroGaussian (Fin.tail σ)))
        (heteroGaussian σ) := by
      rw [heteroGaussian_def, heteroGaussian_def]
      exact (measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 1) ↦ gaussianReal 0 (σ i).toNNReal) 0).symm
    have hmp_a : MeasurePreserving e.symm
        ((gaussianReal 0 a.toNNReal).prod (iidGaussian n a)) (iidGaussian (n + 1) a) := by
      rw [← heteroGaussian_const, ← heteroGaussian_const]; exact hmp_het (fun _ ↦ a)
    have hcons_add (x₀ y₀ : ℝ) (x' y' : Fin n → ℝ) :
        e.symm (x₀, x') + e.symm (y₀, y') = e.symm (x₀ + y₀, x' + y') := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
    let μX := gaussianReal 0 (ρ 0).toNNReal; let μX' := heteroGaussian (Fin.tail ρ)
    let μY := gaussianReal 0 a.toNNReal; let μY' := iidGaussian n a
    let μCond (v' : Fin n → ℝ) : Measure (Fin n → ℝ) := Measure.pi fun i ↦
      gaussianReal (Fin.tail ρ i / (Fin.tail ρ i + a) * v' i)
        (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal
    let μPost (v : Fin (n + 1) → ℝ) : Measure (Fin (n + 1) → ℝ) := Measure.pi fun i ↦
      gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal
    have hm2 : Measurable (fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
        ∫ x' : Fin n → ℝ, φ (e.symm (w.1.1, x')) (e.symm (w.1.2, w.2)) ∂(μCond w.2)) := by
      have hrew : (fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
          ∫ x' : Fin n → ℝ, φ (e.symm (w.1.1, x')) (e.symm (w.1.2, w.2)) ∂(μCond w.2)) =
          fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦ ∫ z' : Fin n → ℝ,
            φ (e.symm (w.1.1, fun i ↦ z' i + Fin.tail ρ i / (Fin.tail ρ i + a) * w.2 i))
              (e.symm (w.1.2, w.2))
            ∂(Measure.pi fun i ↦
              gaussianReal 0 (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal) := by
        ext w; exact integral_pi_gaussianReal_shift _ _ _
          (hφ_meas.comp (Measurable.prodMk (by fun_prop) measurable_const))
      rw [hrew]
      exact (hφ_meas.comp (Measurable.prodMk (by fun_prop) (by fun_prop) :
        Measurable fun u : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦
          (e.symm (u.1.1.1, fun i ↦ u.2 i + Fin.tail ρ i / (Fin.tail ρ i + a) * u.1.2 i),
            e.symm (u.1.1.2, u.1.2)))).stronglyMeasurable.integral_prod_right'.measurable
    let g (x₀ v₀ : ℝ) : ℝ := ∫ v' : Fin n → ℝ,
      (∫ x' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (v₀, v')) ∂(μCond v'))
      ∂(heteroGaussian (Fin.tail fun i ↦ ρ i + a))
    have hg_meas : Measurable (Function.uncurry g) :=
      hm2.stronglyMeasurable.integral_prod_right'.measurable
    have hg_bdd : ∀ x₀ v₀, |g x₀ v₀| ≤ C := fun _ _ ↦
      abs_integral_le_of_abs_le' _ _ fun _ ↦ abs_integral_le_of_abs_le' _ _ fun _ ↦ hφ_bound _ _
    have hlhs_eq :
        ∫ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ), φ p.1 (p.1 + p.2)
            ∂((heteroGaussian ρ).prod (iidGaussian (n + 1) a)) =
          ∫ p : ℝ × ℝ, g p.1 (p.1 + p.2) ∂(μX.prod μY) := by
      have hφ_add : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          φ p.1 (p.1 + p.2)) :=
        hφ_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
      rw [measurePreserving_integral ((hmp_het ρ).prod hmp_a) hφ_add]
      dsimp only [Prod.map]
      have hm_prod1 : Measurable (fun x : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
          φ (e.symm x.1) (e.symm x.1 + e.symm x.2)) :=
        hφ_meas.comp ((e.symm.measurable.comp measurable_fst).prodMk
          ((e.symm.measurable.comp measurable_fst).add (e.symm.measurable.comp measurable_snd)))
      rw [integral_prod _ (integrable_of_bounded_meas' _ hm_prod1 fun _ ↦ hφ_bound _ _)]
      have h1 (x : ℝ × (Fin n → ℝ)) :
          (∫ y : ℝ × (Fin n → ℝ), φ (e.symm x) (e.symm x + e.symm y)
              ∂((gaussianReal 0 a.toNNReal).prod (iidGaussian n a))) =
            ∫ y₀ : ℝ, ∫ y' : Fin n → ℝ,
              φ (e.symm x) (e.symm (x.1 + y₀, x.2 + y')) ∂μY' ∂μY := by
        have hm_y : Measurable (fun y : ℝ × (Fin n → ℝ) ↦ φ (e.symm x) (e.symm x + e.symm y)) :=
          hφ_meas.comp ((measurable_const (a := e.symm x)).prodMk
            ((measurable_const (a := e.symm x)).add e.symm.measurable))
        rw [integral_prod _ (integrable_of_bounded_meas' _ hm_y fun _ ↦ hφ_bound _ _)]
        congr 1 with y₀; congr 1 with y'; rw [hcons_add]
      simp_rw [h1]
      have hm_outer1 : Measurable (fun z : (ℝ × (Fin n → ℝ)) × ℝ ↦
          ∫ y' : Fin n → ℝ, φ (e.symm z.1) (e.symm (z.1.1 + z.2, z.1.2 + y')) ∂μY') :=
        (hφ_meas.comp (Measurable.prodMk (by fun_prop) (by fun_prop) :
          Measurable fun u : ((ℝ × (Fin n → ℝ)) × ℝ) × (Fin n → ℝ) ↦
            (e.symm u.1.1, e.symm (u.1.1.1 + u.1.2, u.1.1.2 + u.2)))).stronglyMeasurable
          |>.integral_prod_right'.measurable
      have hm_outer2 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          ∫ y₀ : ℝ, ∫ y' : Fin n → ℝ, φ (e.symm p) (e.symm (p.1 + y₀, p.2 + y')) ∂μY' ∂μY) :=
        hm_outer1.stronglyMeasurable.integral_prod_right'.measurable
      have hm_g_add : Measurable (fun p : ℝ × ℝ ↦ g p.1 (p.1 + p.2)) :=
        hg_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
      rw [integral_prod _ (integrable_of_bounded_meas' _ hm_outer2
            fun _ ↦ abs_integral_le_of_abs_le' _ _ fun _ ↦
              abs_integral_le_of_abs_le' _ _ fun _ ↦ hφ_bound _ _),
          integral_prod _ (integrable_of_bounded_meas' _ hm_g_add fun _ ↦ hg_bdd _ _)]
      congr 1 with x₀
      have hm_x0_int : Measurable (Function.uncurry fun x' y₀ ↦
          ∫ y' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (x₀ + y₀, x' + y')) ∂μY') :=
        (hφ_meas.comp (Measurable.prodMk (by fun_prop) (by fun_prop) :
          Measurable fun u : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
            (e.symm (x₀, u.1.1), e.symm (x₀ + u.1.2, u.1.1 + u.2)))).stronglyMeasurable
          |>.integral_prod_right'.measurable
      rw [integral_integral_swap (integrable_of_bounded_meas' _ hm_x0_int
        fun _ ↦ abs_integral_le_of_abs_le' _ _ fun _ ↦ hφ_bound _ _)]
      congr 1 with y₀; dsimp only
      have hm_prod2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          φ (e.symm (x₀, p.1)) (e.symm (x₀ + y₀, p.1 + p.2))) :=
        hφ_meas.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
      rw [← integral_prod _ (integrable_of_bounded_meas' _ hm_prod2 fun _ ↦ hφ_bound _ _)]
      have hm_ih : Measurable (Function.uncurry fun x' v' : Fin n → ℝ ↦
          φ (e.symm (x₀, x')) (e.symm (x₀ + y₀, v'))) :=
        hφ_meas.comp (Measurable.prodMk (by fun_prop) (by fun_prop) :
          Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
            (e.symm (x₀, q.1), e.symm (x₀ + y₀, q.2)))
      have h_ih := heteroGaussian_posterior_integral_nonneg n (fun i ↦ hρ i.succ) ha
        hm_ih (fun _ _ ↦ hφ_bound _ _)
      rwa [← Fin.tail_def] at h_ih
    have h1d :
        ∫ p : ℝ × ℝ, g p.1 (p.1 + p.2) ∂(μX.prod μY) =
          ∫ v₀ : ℝ,
            (∫ x₀ : ℝ, g x₀ v₀
              ∂(gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal))
            ∂(gaussianReal 0 (ρ 0 + a).toNNReal) := by
      rcases (hρ 0).eq_or_lt with hρ0 | hρ0
      · have hμX : μX = Measure.dirac 0 := by
          dsimp only [μX]; rw [← hρ0, Real.toNNReal_zero, gaussianReal_zero_var]
        have hg_add : Measurable (fun p : ℝ × ℝ ↦ g p.1 (p.1 + p.2)) :=
          hg_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
        rw [hμX, Measure.dirac_prod,
          integral_map (by fun_prop : Measurable (Prod.mk (0 : ℝ))).aemeasurable
            hg_add.aestronglyMeasurable]
        simp [zero_add, ← hρ0, μY]
      · exact gaussian_posterior_integral hρ0 ha hg_meas hg_bdd
    have hm_post_v : Measurable (fun v : Fin (n + 1) → ℝ ↦ ∫ x, φ x v ∂(μPost v)) := by
      have hrew : (fun v : Fin (n + 1) → ℝ ↦ ∫ x, φ x v ∂(μPost v)) =
          fun v : Fin (n + 1) → ℝ ↦
            ∫ z : Fin (n + 1) → ℝ, φ (fun i ↦ z i + ρ i / (ρ i + a) * v i) v
              ∂(Measure.pi fun i ↦ gaussianReal 0 (ρ i * a / (ρ i + a)).toNNReal) := by
        ext v; exact integral_pi_gaussianReal_shift _ _ _
          (hφ_meas.comp (Measurable.prodMk (by fun_prop) measurable_const))
      rw [hrew]
      have hm_arg : Measurable (fun u : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          φ (fun i ↦ u.2 i + ρ i / (ρ i + a) * u.1 i) u.1) :=
        hφ_meas.comp ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).comp measurable_snd
          |>.add (((measurable_pi_apply i).comp measurable_fst).const_mul _)).prodMk measurable_fst)
      exact hm_arg.stronglyMeasurable.integral_prod_right'.measurable
    have hm_post_pair : Measurable (fun z : ℝ × (Fin n → ℝ) ↦
        ∫ x, φ x (e.symm z) ∂(μPost (e.symm z))) := hm_post_v.comp e.symm.measurable
    rw [hlhs_eq, h1d, measurePreserving_integral (hmp_het fun i ↦ ρ i + a) hm_post_v,
      integral_prod _ (integrable_of_bounded_meas' _ hm_post_pair
        fun _ ↦ abs_integral_le_of_abs_le' _ _ fun _ ↦ hφ_bound _ _)]
    congr 1 with v₀
    have hm_swap : Measurable (Function.uncurry fun x₀ v' ↦
        ∫ x' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (v₀, v')) ∂(μCond v')) := by
      have hrew :
          (Function.uncurry fun x₀ v' ↦
            ∫ x' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (v₀, v')) ∂(μCond v')) =
          fun q : ℝ × (Fin n → ℝ) ↦ ∫ z' : Fin n → ℝ,
            φ (e.symm (q.1, fun i ↦ z' i + Fin.tail ρ i / (Fin.tail ρ i + a) * q.2 i))
              (e.symm (v₀, q.2))
            ∂(Measure.pi fun i ↦
              gaussianReal 0 (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal) := by
        ext ⟨x₀, v'⟩; exact integral_pi_gaussianReal_shift _ _ _
          (hφ_meas.comp (Measurable.prodMk (by fun_prop) (measurable_const (a := e.symm (v₀, v')))))
      rw [hrew]
      exact (hφ_meas.comp (Measurable.prodMk (by fun_prop) (by fun_prop) :
        Measurable fun u : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) ↦
          (e.symm (u.1.1, fun i ↦ u.2 i + Fin.tail ρ i / (Fin.tail ρ i + a) * u.1.2 i),
            e.symm (v₀, u.1.2)))).stronglyMeasurable.integral_prod_right'.measurable
    rw [integral_integral_swap (integrable_of_bounded_meas' _ hm_swap
      fun _ ↦ abs_integral_le_of_abs_le' _ _ fun _ ↦ hφ_bound _ _)]
    congr 1 with v'
    have hmp_post : MeasurePreserving e.symm
        ((gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal).prod (μCond v'))
        (μPost (e.symm (v₀, v'))) := by
      have h0 : gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal =
          gaussianReal (ρ 0 / (ρ 0 + a) * e.symm (v₀, v') 0) (ρ 0 * a / (ρ 0 + a)).toNNReal := by
        simp [e]
      have htail : μCond v' = Measure.pi (Fin.tail fun i : Fin (n + 1) ↦
          gaussianReal (ρ i / (ρ i + a) * e.symm (v₀, v') i) (ρ i * a / (ρ i + a)).toNNReal) := by
        dsimp only [μCond]; congr 1
      rw [h0, htail]
      exact (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦
        gaussianReal (ρ i / (ρ i + a) * e.symm (v₀, v') i) (ρ i * a / (ρ i + a)).toNNReal) 0).symm
    have hm_post_y : Measurable (fun x : Fin (n + 1) → ℝ ↦ φ x (e.symm (v₀, v'))) :=
      hφ_meas.comp (measurable_id.prodMk (measurable_const (a := e.symm (v₀, v'))))
    have hm_post_x : Measurable (fun x : ℝ × (Fin n → ℝ) ↦ φ (e.symm x) (e.symm (v₀, v'))) :=
      hφ_meas.comp (e.symm.measurable.prodMk (measurable_const (a := e.symm (v₀, v'))))
    rw [measurePreserving_integral hmp_post hm_post_y,
      integral_prod _ (integrable_of_bounded_meas' _ hm_post_x fun _ ↦ hφ_bound _ _)]

/-- Supremum posterior probability bound for a triple `(X, X + G_Adv, G_Dec)` with non-negative
coordinate variances `ρ i ≥ 0`, `a > 0`, and independent auxiliary probability measure `ν`. -/
theorem heteroGaussian_prod_posterior_le_sup {n : ℕ} {ρ : Fin n → ℝ} {a : ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (ha : 0 < a) (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    {F : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))} (hF : MeasurableSet F) :
    ((heteroGaussian ρ).prod ((iidGaussian n a).prod ν)).real
      {q | (q.1, q.1 + q.2.1, q.2.2) ∈ F} ≤
    sSup (Set.range fun s : Fin n → ℝ ↦
      ((Measure.pi fun i ↦
          gaussianReal (ρ i / (ρ i + a) * s i) (ρ i * a / (ρ i + a)).toNNReal).prod ν).real
        {w | (w.1, s, w.2) ∈ F}) := by
  let μPost (s : Fin n → ℝ) : Measure (Fin n → ℝ) :=
    Measure.pi fun i ↦ gaussianReal (ρ i / (ρ i + a) * s i) (ρ i * a / (ρ i + a)).toNNReal
  let φ (x s : Fin n → ℝ) : ℝ := ν.real {z | (x, s, z) ∈ F}
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have hrew : Function.uncurry φ = fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∫ z : Fin n → ℝ, F.indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2, z) ∂ν := by
      ext ⟨x, s⟩; dsimp only [Function.uncurry, φ]
      rw [show {z : Fin n → ℝ | (x, s, z) ∈ F} = (fun z ↦ (x, s, z)) ⁻¹' F from rfl,
        ← integral_indicator_one (hF.preimage (by fun_prop))]; rfl
    rw [hrew]
    exact ((measurable_const.indicator hF).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hlhs :
      ((heteroGaussian ρ).prod ((iidGaussian n a).prod ν)).real
        {q | (q.1, q.1 + q.2.1, q.2.2) ∈ F} =
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), φ p.1 (p.1 + p.2)
        ∂((heteroGaussian ρ).prod (iidGaussian n a)) := by
    let Q := {q : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) | (q.1, q.1 + q.2.1, q.2.2) ∈ F}
    have hmeas_q : MeasurableSet Q := hF.preimage (by fun_prop)
    have hint_Q : Integrable (Q.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ))
        ((heteroGaussian ρ).prod ((iidGaussian n a).prod ν)) :=
      (integrable_const (1 : ℝ)).indicator hmeas_q
    rw [← integral_indicator_one hmeas_q, integral_prod _ hint_Q]
    have hinner (g : Fin n → ℝ) :
        (∫ r : (Fin n → ℝ) × (Fin n → ℝ),
          Q.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (g, r)
            ∂((iidGaussian n a).prod ν)) =
        ∫ y : Fin n → ℝ, φ g (g + y) ∂(iidGaussian n a) := by
      have hq_g : Measurable (fun r : (Fin n → ℝ) × (Fin n → ℝ) ↦
          Q.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (g, r)) :=
        (measurable_const.indicator hmeas_q).comp (measurable_const.prodMk measurable_id)
      rw [integral_prod (fun r ↦ Q.indicator
          (1 : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (g, r))
        (integrable_of_bounded_meas' _ hq_g (C := 1)
          fun _ ↦ by dsimp only [Set.indicator]; split_ifs <;> norm_num)]
      congr 1 with y; dsimp only [φ]
      rw [show {z : Fin n → ℝ | (g, g + y, z) ∈ F} = (fun z ↦ (g, g + y, z)) ⁻¹' F from rfl,
        ← integral_indicator_one (hF.preimage (by fun_prop))]; rfl
    simp_rw [hinner]
    have hφ_comp_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ φ p.1 (p.1 + p.2)) :=
      hφ_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
    have hφ_comp_bdd : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), |φ p.1 (p.1 + p.2)| ≤ 1 := fun p ↦ by
      dsimp only [φ]; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    rw [integral_prod _ (integrable_of_bounded_meas' _ hφ_comp_meas hφ_comp_bdd)]
  have hφ_bdd : ∀ x s : Fin n → ℝ, |φ x s| ≤ 1 := fun _ _ ↦ by
    dsimp only [φ]; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [hlhs, heteroGaussian_posterior_integral_nonneg n hρ ha hφ_meas hφ_bdd]
  have hpost (s : Fin n → ℝ) :
      (∫ x : Fin n → ℝ, φ x s
        ∂(Measure.pi fun i ↦
          gaussianReal (ρ i / (ρ i + a) * s i) (ρ i * a / (ρ i + a)).toNNReal)) =
        ((μPost s).prod ν).real {w | (w.1, s, w.2) ∈ F} := by
    let W := {w : (Fin n → ℝ) × (Fin n → ℝ) | (w.1, s, w.2) ∈ F}
    have hmeas_w : MeasurableSet W := hF.preimage (by fun_prop)
    have hint_W : Integrable (W.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ))
        ((μPost s).prod ν) := (integrable_const (1 : ℝ)).indicator hmeas_w
    rw [← integral_indicator_one hmeas_w, integral_prod _ hint_W]
    congr 1 with x; dsimp only [φ]
    rw [show {z : Fin n → ℝ | (x, s, z) ∈ F} = (fun z ↦ (x, s, z)) ⁻¹' F from rfl,
      ← integral_indicator_one (hF.preimage (by fun_prop))]; rfl
  simp_rw [hpost]
  let S := Set.range fun s : Fin n → ℝ ↦ ((μPost s).prod ν).real {w | (w.1, s, w.2) ∈ F}
  have hbdd : BddAbove S := ⟨1, by rintro _ ⟨s, rfl⟩; exact measureReal_le_one⟩
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
    (integrable_const (sSup S)) (ae_of_all _ fun s ↦ le_csSup hbdd ⟨s, rfl⟩)).trans_eq
    (by dsimp only [S, μPost]; simp)

/-! ### 5. Level monotonicity and next-level helpers -/

/-- `residualAdvVar ρDec ρDelta ρAdv` is monotone non-decreasing on `[0, ∞)`. -/
theorem residualAdvVar_mono {ρDec ρDelta ρAdv a b : ℝ}
    (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv) (ha : 0 ≤ a) (hab : a ≤ b) :
    residualAdvVar ρDec ρDelta ρAdv a ≤ residualAdvVar ρDec ρDelta ρAdv b := by
  rw [residualAdvVar_def, residualAdvVar_def, add_le_add_iff_right]
  have ha2 : a ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; exact hab)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : 0 ≤ (b ^ 2 - a ^ 2) * (ρDelta * ρAdv ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ha2) (by positivity)
  linarith [show b ^ 2 * ρDelta * ρAdv * (a ^ 2 * ρDelta + ρAdv) -
      a ^ 2 * ρDelta * ρAdv * (b ^ 2 * ρDelta + ρAdv) =
    (b ^ 2 - a ^ 2) * (ρDelta * ρAdv ^ 2) by ring]

/-- Whenever `k < 1`, the next overlay level `overlayNextLevel K k` belongs to
`overlayExtendedLevels K` and satisfies `k < overlayNextLevel K k`. -/
theorem overlayNextLevel_mem_and_gt {K : Finset ℝ} {k : ℝ} (hk1 : k < 1) :
    overlayNextLevel K k ∈ overlayExtendedLevels K ∧ k < overlayNextLevel K k := by
  have hS : ((overlayExtendedLevels K).filter fun d ↦ k < d).Nonempty :=
    ⟨1, Finset.mem_filter.mpr
      ⟨by rw [overlayExtendedLevels_def]; exact Finset.mem_insert_self 1 K, hk1⟩⟩
  rw [overlayNextLevel_eq_min' K k hS]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hS)).1,
    (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2⟩

/-- Any element `d ∈ overlayExtendedLevels K` strictly greater than `k` is at least
`overlayNextLevel K k`. -/
theorem overlayNextLevel_le_of_mem_of_lt {K : Finset ℝ} {k d : ℝ}
    (hd : d ∈ overlayExtendedLevels K) (hkd : k < d) : overlayNextLevel K k ≤ d := by
  rw [overlayNextLevel_eq_min' K k ⟨d, Finset.mem_filter.mpr ⟨hd, hkd⟩⟩]
  exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨hd, hkd⟩)

end Papers.arxiv_2111_06386

end
