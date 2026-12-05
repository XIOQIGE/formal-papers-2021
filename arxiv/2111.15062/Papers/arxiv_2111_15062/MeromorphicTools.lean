module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15062.MeromorphicContinuation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Analytic and Block-Factorization Tools for Meromorphic Continuation

This module provides the unit-cube Fubini identities, holomorphic coordinate-wise Taylor expansion
with integral remainder, parametric cube-power integral analyticity, and constant-tail-start block
factorization of `sigmaPhi` used to prove the global meromorphic continuation of $I_\sigma$ and
$\zeta^{\mathcal{C}}$ in `Papers/arxiv_2111_15062/MeromorphicTheorem.lean` (`arXiv:2111.15062v2`,
`main.tex`, Section 2, v2 lines 267–313).

## Main declarations

- `Papers.arxiv_2111_15062.unitCube`, `Papers.arxiv_2111_15062.unitIntervalNhd`,
  `Papers.arxiv_2111_15062.unitCubeNhd`: the open unit cube $(0, 1)^d$ and star-shaped complex
  thickening around $[0, 1]^r$.
- `Papers.arxiv_2111_15062.integral_Ioo_cpow_sub_one`,
  `Papers.arxiv_2111_15062.integrableOn_unitCube_prod`,
  `Papers.arxiv_2111_15062.integral_unitCube_snoc`,
  `Papers.arxiv_2111_15062.integral_unitCube_add`: unit-cube power integral and Fubini
  decompositions.
- `Papers.arxiv_2111_15062.coordPartialDeriv`, `Papers.arxiv_2111_15062.coordEvalZero`,
  `Papers.arxiv_2111_15062.coordTaylorRem`, `Papers.arxiv_2111_15062.coordTaylor_expansion`:
  holomorphic coordinate-wise Taylor expansion with analytic integral remainder.
- `Papers.arxiv_2111_15062.fillBlock`, `Papers.arxiv_2111_15062.integrableOn_cubePower`,
  `Papers.arxiv_2111_15062.analyticOnNhd_cubePowerIntegral`: integrability and holomorphicity of
  block cube-power integrals.
- `Papers.arxiv_2111_15062.blockProd`, `Papers.arxiv_2111_15062.blockPhi`,
  `Papers.arxiv_2111_15062.blockPhi_blockProd_eq`,
  `Papers.arxiv_2111_15062.exists_delta_blockPhi_analytic`: factorization of `sigmaPhi` through
  block prefix products within constant-`sigmaTailStart` blocks and analyticity on a thickening.

## Source correspondence

- Supporting analysis for repaired Proposition `\label{ac}` (`v2 lines 267–308`) and Theorem
  `\label{cmzv}` (`v2 lines 120–125`, `310`), consumed by
  `Papers/arxiv_2111_15062/MeromorphicTheorem.lean`.

## Formalization Notes

See `Papers/arxiv_2111_15062/README.md` and `prop_ac_literal_counterexample` in
`Papers/arxiv_2111_15062/MeromorphicContinuation.lean`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Unit-Cube Fubini and Star-Shaped Complex Neighborhoods -/

section CubeAndNhd

/-- The open unit cube $(0, 1)^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1

/-- Definitional characterization of `unitCube`. -/
lemma unitCube_def (d : ℕ) :
    unitCube d = Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1 := by rfl

@[simp, grind =]
lemma mem_unitCube_iff {d : ℕ} {y : Fin d → ℝ} :
    y ∈ unitCube d ↔ ∀ j : Fin d, y j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitCube_def, Set.mem_univ_pi]

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- The open $\delta$-thickening of $[0, 1]$ inside $\mathbb{C}$. -/
def unitIntervalNhd (δ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖z - (t : ℂ)‖ < δ}

/-- Definitional characterization of `unitIntervalNhd`. -/
lemma unitIntervalNhd_def (δ : ℝ) :
    unitIntervalNhd δ = {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖z - (t : ℂ)‖ < δ} := by rfl

@[simp, grind =]
lemma mem_unitIntervalNhd_iff {δ : ℝ} {z : ℂ} :
    z ∈ unitIntervalNhd δ ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖z - (t : ℂ)‖ < δ := by
  rw [unitIntervalNhd_def]; rfl

/-- The open $\delta$-thickening of $[0, 1]^r$ inside $\mathbb{C}^r$. -/
def unitCubeNhd (r : ℕ) (δ : ℝ) : Set (Fin r → ℂ) :=
  Set.univ.pi fun _ : Fin r ↦ unitIntervalNhd δ

/-- Definitional characterization of `unitCubeNhd`. -/
lemma unitCubeNhd_def (r : ℕ) (δ : ℝ) :
    unitCubeNhd r δ = Set.univ.pi fun _ : Fin r ↦ unitIntervalNhd δ := by rfl

@[simp, grind =]
lemma mem_unitCubeNhd_iff {r : ℕ} {δ : ℝ} {u : Fin r → ℂ} :
    u ∈ unitCubeNhd r δ ↔ ∀ p : Fin r, u p ∈ unitIntervalNhd δ := by
  rw [unitCubeNhd_def, Set.mem_univ_pi]

lemma isOpen_unitIntervalNhd (δ : ℝ) : IsOpen (unitIntervalNhd δ) := by
  have heq : unitIntervalNhd δ = ⋃ t ∈ Set.Icc (0 : ℝ) 1, ball (t : ℂ) δ := by
    ext z
    simp [mem_unitIntervalNhd_iff, Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

lemma isOpen_unitCubeNhd (r : ℕ) (δ : ℝ) : IsOpen (unitCubeNhd r δ) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_unitIntervalNhd δ

lemma ofReal_mem_unitIntervalNhd {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t : ℂ) ∈ unitIntervalNhd δ :=
  mem_unitIntervalNhd_iff.mpr ⟨t, ht, by simpa using hδ⟩

lemma zero_mem_unitIntervalNhd {δ : ℝ} (hδ : 0 < δ) : (0 : ℂ) ∈ unitIntervalNhd δ := by
  simpa using ofReal_mem_unitIntervalNhd hδ (Set.left_mem_Icc.mpr zero_le_one)

lemma zero_mem_unitCubeNhd {r : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (0 : Fin r → ℂ) ∈ unitCubeNhd r δ :=
  mem_unitCubeNhd_iff.mpr fun _ ↦ zero_mem_unitIntervalNhd hδ

private lemma smul_mem_unitIntervalNhd {δ τ : ℝ} {z : ℂ} (hz : z ∈ unitIntervalNhd δ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (τ : ℂ) * z ∈ unitIntervalNhd δ := by
  rcases mem_unitIntervalNhd_iff.mp hz with ⟨t, ht, hdist⟩
  refine mem_unitIntervalNhd_iff.mpr ⟨τ * t, ⟨mul_nonneg hτ.1 ht.1, ?_⟩, ?_⟩
  · calc τ * t ≤ 1 * 1 := mul_le_mul hτ.2 ht.2 ht.1 zero_le_one
      _ = 1 := one_mul 1
  · rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hdist

private lemma update_mem_unitCubeNhd {r : ℕ} {δ : ℝ} {u : Fin r → ℂ} (hu : u ∈ unitCubeNhd r δ)
    (p : Fin r) {z : ℂ} (hz : z ∈ unitIntervalNhd δ) :
    Function.update u p z ∈ unitCubeNhd r δ := by
  refine mem_unitCubeNhd_iff.mpr fun q ↦ ?_
  by_cases hqp : q = p
  · subst hqp; simpa using hz
  · simpa [Function.update_of_ne hqp] using (mem_unitCubeNhd_iff.mp hu) q

private lemma neg_log_mul_rpow_le' {t η : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) :
    (-Real.log t) * t ^ η ≤ η⁻¹ := by
  have ht1 : 0 < t⁻¹ := inv_pos.mpr ht.1
  have hlog : Real.log ((t⁻¹) ^ η) ≤ (t⁻¹) ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht1 η)
  rw [Real.log_rpow ht1, Real.log_inv] at hlog
  have hle : η * (-Real.log t) ≤ (t⁻¹) ^ η := by linarith
  have htη : 0 < t ^ η := Real.rpow_pos_of_pos ht.1 η
  calc (-Real.log t) * t ^ η = η⁻¹ * (η * (-Real.log t)) * t ^ η := by
        field_simp [hη.ne']
    _ ≤ η⁻¹ * ((t⁻¹) ^ η) * t ^ η := by gcongr
    _ = η⁻¹ := by
        rw [Real.inv_rpow ht.1.le, mul_assoc, inv_mul_cancel₀ htη.ne', mul_one]

/-- Integrability and evaluation $\int_0^1 t^{z - 1}\,dt = z^{-1}$ for $\mathrm{Re}(z) > 0$. -/
theorem integral_Ioo_cpow_sub_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (z - 1)) = z⁻¹ := by
  have hre : -1 < (z - 1).re := by simp; linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).mpr hre
  refine ⟨hint, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre)]
  have hne : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have hadd : z - 1 + 1 = z := by ring
  rw [hadd, Complex.ofReal_zero, Complex.zero_cpow hne, Complex.ofReal_one, Complex.one_cpow,
    sub_zero, one_div]

private lemma unitCube_snoc_mem_iff {d : ℕ} {y : Fin d → ℝ} {t : ℝ} :
    Fin.snoc y t ∈ unitCube (d + 1) ↔ y ∈ unitCube d ∧ t ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [mem_unitCube_iff]
  constructor
  · intro h
    exact ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last d)⟩
  · rintro ⟨hy, ht⟩ i
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · simpa using hy j
    · simpa using ht

private lemma unitCube_snoc_aux (d : ℕ) :
    let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    MeasurePreserving em volume volume ∧
    (∀ p : ℝ × (Fin d → ℝ), em.symm p = Fin.snoc p.2 p.1) ∧
    em.symm ⁻¹' unitCube (d + 1) = Set.Ioo (0 : ℝ) 1 ×ˢ unitCube d := by
  dsimp only
  have hsymm : ∀ p : ℝ × (Fin d → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm p =
        Fin.snoc p.2 p.1 := fun p ↦ by
    ext i
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;> simp
  refine ⟨volume_preserving_piFinSuccAbove _ _, hsymm, ?_⟩
  ext ⟨t, y⟩
  simp only [mem_preimage, hsymm, unitCube_snoc_mem_iff, mem_prod, and_comm]

/-- Product of integrable functions on $(0, 1)$ is integrable on `unitCube d`. -/
theorem integrableOn_unitCube_prod {d : ℕ} {g : Fin d → ℝ → ℝ}
    (hg : ∀ j : Fin d, IntegrableOn (g j) (Set.Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun y : Fin d → ℝ ↦ ∏ j : Fin d, g j (y j)) (unitCube d) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have huniv : unitCube 0 = Set.univ := Set.eq_univ_of_forall fun _ j ↦ Fin.elim0 j
    exact integrableOn_const
      (by rw [huniv, volume_pi, Measure.pi_empty_univ]; exact ENNReal.one_ne_top)
  | succ d ih =>
    let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    obtain ⟨hmp, hsymm, hpre⟩ := unitCube_snoc_aux d
    rw [← hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding, hpre]
    have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        g (Fin.last d) p.1 * ∏ j : Fin d, g j.castSucc (p.2 j))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (unitCube d))) :=
      (hg (Fin.last d)).mul_prod (ih fun j ↦ hg j.castSucc)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    refine hprod.congr (Filter.Eventually.of_forall fun ⟨t, y⟩ ↦ ?_)
    simp only [Function.comp_apply, hsymm, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, mul_comm]

private lemma integrableOn_unitCube_snoc_swap {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin (d + 1) → ℝ) → E} (hf : IntegrableOn f (unitCube (d + 1))) :
    Integrable (fun q : (Fin d → ℝ) × ℝ ↦ f (Fin.snoc q.1 q.2))
      ((volume.restrict (unitCube d)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  obtain ⟨hmp, hsymm, hpre⟩ := unitCube_snoc_aux d
  have hf_emb : IntegrableOn (f ∘ em.symm) (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube d) := by
    rw [← hpre, hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding]
    exact hf
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_emb
  exact hf_emb.swap.congr (Filter.Eventually.of_forall fun ⟨y, t⟩ ↦ congrArg f (hsymm (t, y)))

/-- Fubini peeling of the last coordinate on `unitCube (d + 1)`. -/
theorem integral_unitCube_snoc {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin (d + 1) → ℝ) → E} (hf : IntegrableOn f (unitCube (d + 1))) :
    (∫ x in unitCube (d + 1), f x) =
      ∫ y in unitCube d, ∫ t in Set.Ioo (0 : ℝ) 1, f (Fin.snoc y t) := by
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  obtain ⟨hmp, hsymm, hpre⟩ := unitCube_snoc_aux d
  have hLHS : (∫ x in unitCube (d + 1), f x) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ unitCube d, f (em.symm p) := by
    rw [← hpre,
      ← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding f (unitCube (d + 1)), hpre]
  rw [hLHS, Measure.volume_eq_prod, ← setIntegral_prod_swap]
  have heq : (fun q : (Fin d → ℝ) × ℝ ↦ f (em.symm q.swap)) =
      fun q : (Fin d → ℝ) × ℝ ↦ f (Fin.snoc q.1 q.2) := by
    ext ⟨y, t⟩; exact congrArg f (hsymm (t, y))
  rw [heq]
  have hf_swap := integrableOn_unitCube_snoc_swap hf
  rw [Measure.prod_restrict] at hf_swap
  exact setIntegral_prod _ hf_swap

private lemma integrableOn_unitCube_integral_snoc {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin (d + 1) → ℝ) → E} (hf : IntegrableOn f (unitCube (d + 1))) :
    IntegrableOn (fun y : Fin d → ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, f (Fin.snoc y t)) (unitCube d) :=
  (integrableOn_unitCube_snoc_swap hf).integral_prod_left

private lemma fin_snoc_append {L d : ℕ} (y₁ : Fin L → ℝ) (y₂ : Fin d → ℝ) (t : ℝ) :
    Fin.snoc (Fin.append y₁ y₂) t = Fin.append y₁ (Fin.snoc y₂ t) := by
  ext i
  refine Fin.addCases (m := L) (n := d + 1) (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    have hcast : Fin.castAdd (d + 1) j = (Fin.castAdd d j).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · have hnat : Fin.natAdd L k.castSucc = (Fin.natAdd L k).castSucc := Fin.ext (by simp)
      rw [hnat, Fin.snoc_castSucc, Fin.append_right, Fin.snoc_castSucc]
    · have hlast : Fin.natAdd L (Fin.last d) = Fin.last (L + d) := Fin.ext (by simp)
      rw [hlast, Fin.snoc_last]
      exact Fin.snoc_last (α := fun _ ↦ ℝ) t (Fin.append y₁ y₂)

/-- Fubini block decomposition on `unitCube (L + d)`. -/
theorem integral_unitCube_add {L d : ℕ} {f : (Fin (L + d) → ℝ) → ℂ}
    (hf : IntegrableOn f (unitCube (L + d)))
    (hf_slice : ∀ y₁ ∈ unitCube L,
      IntegrableOn (fun y₂ : Fin d → ℝ ↦ f (Fin.append y₁ y₂)) (unitCube d)) :
    (∫ x in unitCube (L + d), f x) =
      ∫ y₁ in unitCube L, ∫ y₂ in unitCube d, f (Fin.append y₁ y₂) := by
  induction d with
  | zero =>
    refine setIntegral_congr_fun (measurableSet_unitCube L) fun y₁ _ ↦ ?_
    have huniv : unitCube 0 = Set.univ := Set.eq_univ_of_forall fun _ j ↦ Fin.elim0 j
    have hconst : (fun y₂ : Fin 0 → ℝ ↦ f (Fin.append y₁ y₂)) = fun _ ↦ f y₁ := by
      ext y₂; congr 1; exact Fin.append_right_nil y₁ y₂ rfl
    rw [huniv, hconst, setIntegral_const, Measure.real, volume_pi, Measure.pi_empty_univ]
    simp
  | succ d ih =>
    have hsnoc : (∫ x in unitCube (L + (d + 1)), f x) =
        ∫ y in unitCube (L + d), ∫ t in Set.Ioo (0 : ℝ) 1, f (Fin.snoc y t) :=
      integral_unitCube_snoc (d := L + d) hf
    rw [hsnoc]
    have hg_int := integrableOn_unitCube_integral_snoc (d := L + d) hf
    have hg_slice : ∀ y₁ ∈ unitCube L,
        IntegrableOn (fun y₂ : Fin d → ℝ ↦
          ∫ t in Set.Ioo (0 : ℝ) 1, f (Fin.snoc (Fin.append y₁ y₂) t)) (unitCube d) := by
      intro y₁ hy₁
      exact (integrableOn_unitCube_integral_snoc (hf_slice y₁ hy₁)).congr_fun
        (fun y₂ _ ↦ by simp only [fin_snoc_append]) (measurableSet_unitCube d)
    rw [ih hg_int hg_slice]
    refine setIntegral_congr_fun (measurableSet_unitCube L) fun y₁ hy₁ ↦ ?_
    rw [integral_unitCube_snoc (hf_slice y₁ hy₁)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y₂ _ ↦ ?_
    simp only [fin_snoc_append]

end CubeAndNhd

/-! ### 2. Partial Derivatives, Holomorphic Taylor Remainder, and Cube-Power Integrals -/

section HolomorphicTools

/-- Iterated complex partial derivative of $F(s, u)$ with respect to the $u_p$ coordinate. -/
noncomputable def coordPartialDeriv {r : ℕ} (p : Fin r) :
    ℕ → ((Fin r → ℂ) × (Fin r → ℂ) → ℂ) → ((Fin r → ℂ) × (Fin r → ℂ) → ℂ)
  | 0, F => F
  | k + 1, F => fun x ↦ fderiv ℂ (coordPartialDeriv p k F) x (0, Pi.single p (1 : ℂ))

/-- Analyticity is preserved under iterated coordinate partial differentiation. -/
theorem analyticOnNhd_coordPartialDeriv {r : ℕ} (p : Fin r) (k : ℕ)
    {S : Set ((Fin r → ℂ) × (Fin r → ℂ))} {F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F S) :
    AnalyticOnNhd ℂ (coordPartialDeriv p k F) S := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    intro x hx
    exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : Fin r → ℂ), Pi.single p (1 : ℂ))).analyticAt
      (fderiv ℂ (coordPartialDeriv p k F) x)).comp (ih.fderiv x hx)

private noncomputable def coordScaleBaseCLM {r : ℕ} (p : Fin r) :
    ((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
  (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ)).prod
    (ContinuousLinearMap.pi fun q ↦
      if q = p then 0
      else (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) q).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin r → ℂ)))

private noncomputable def coordScaleDirCLM {r : ℕ} (p : Fin r) :
    ((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
  (0 : ((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] (Fin r → ℂ)).prod
    (ContinuousLinearMap.pi fun q ↦
      if q = p then (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) p).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin r → ℂ))
      else 0)

private noncomputable def coordScaleCLM {r : ℕ} (p : Fin r) (τ : ℝ) :
    ((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
  coordScaleBaseCLM p + (τ : ℂ) • coordScaleDirCLM p

private lemma coordScaleCLM_apply {r : ℕ} (p : Fin r) (τ : ℝ) (x : (Fin r → ℂ) × (Fin r → ℂ)) :
    coordScaleCLM p τ x = (x.1, Function.update x.2 p ((τ : ℂ) * x.2 p)) := by
  ext q
  · simp [coordScaleCLM, coordScaleBaseCLM, coordScaleDirCLM]
  · simp only [coordScaleCLM, coordScaleBaseCLM, coordScaleDirCLM, add_apply, smul_apply,
      ContinuousLinearMap.prod_apply]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]

private lemma continuous_coordScaleCLM {r : ℕ} (p : Fin r) :
    Continuous (fun τ : ℝ ↦ coordScaleCLM p τ) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

private lemma continuous_coordScale_apply {r : ℕ} (p : Fin r) :
    Continuous (fun q : ((Fin r → ℂ) × (Fin r → ℂ)) × ℝ ↦ coordScaleCLM p q.2 q.1) := by
  have heq : (fun q : ((Fin r → ℂ) × (Fin r → ℂ)) × ℝ ↦ coordScaleCLM p q.2 q.1) =
      fun q ↦ (q.1.1, fun i ↦ if i = p then (q.2 : ℂ) * q.1.2 p else q.1.2 i) := by
    ext ⟨x, τ⟩ i
    · simp [coordScaleCLM_apply]
    · simp only [coordScaleCLM_apply]
      by_cases hip : i = p
      · subst hip; simp
      · simp [hip]
  rw [heq]
  refine Continuous.prodMk (continuous_fst.comp continuous_fst) (continuous_pi fun i ↦ ?_)
  by_cases hip : i = p
  · simp only [hip, ↓reduceIte]
    exact (Complex.continuous_ofReal.comp continuous_snd).mul
      ((continuous_apply p).comp (continuous_snd.comp continuous_fst))
  · simp only [hip, ↓reduceIte]
    exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)

private lemma opNorm_coordScaleCLM_le_one {r : ℕ} (p : Fin r) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ‖coordScaleCLM p τ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, coordScaleCLM_apply, Prod.norm_def, Prod.norm_def]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right ‖x.1‖ ‖x.2‖))
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro q
  by_cases hqp : q = p
  · subst hqp
    simp only [Function.update_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (norm_le_pi_norm x.2 q)
  · simp only [Function.update_of_ne hqp]
    exact norm_le_pi_norm x.2 q

/-- Evaluation of $F(s, u)$ with the $u_p$ coordinate set to $0$. -/
def coordEvalZero {r : ℕ} (p : Fin r)
    (F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ) : (Fin r → ℂ) × (Fin r → ℂ) → ℂ :=
  fun x ↦ F (x.1, Function.update x.2 p 0)

/-- Definitional characterization of `coordEvalZero`. -/
lemma coordEvalZero_def {r : ℕ} (p : Fin r) (F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ)
    (x : (Fin r → ℂ) × (Fin r → ℂ)) :
    coordEvalZero p F x = F (x.1, Function.update x.2 p 0) := by rfl

@[simp, grind =]
lemma coordEvalZero_apply {r : ℕ} (p : Fin r) (F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ)
    (x : (Fin r → ℂ) × (Fin r → ℂ)) :
    coordEvalZero p F x = F (x.1, Function.update x.2 p 0) := by rfl

/-- Analyticity is preserved by evaluating the $u_p$ coordinate at $0$. -/
theorem analyticOnNhd_coordEvalZero {r : ℕ} (p : Fin r) {V : Set (Fin r → ℂ)} {δ : ℝ}
    (hδ : 0 < δ) {F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (V ×ˢ unitCubeNhd r δ)) :
    AnalyticOnNhd ℂ (coordEvalZero p F) (V ×ˢ unitCubeNhd r δ) := by
  have hcomp : coordEvalZero p F = F ∘ coordScaleCLM p 0 := by
    ext y; simp [coordEvalZero_apply, coordScaleCLM_apply]
  rw [hcomp]
  intro x hx
  have hmem : coordScaleCLM p 0 x ∈ V ×ˢ unitCubeNhd r δ := by
    rw [coordScaleCLM_apply]
    exact ⟨hx.1, update_mem_unitCubeNhd hx.2 p (by simpa using zero_mem_unitIntervalNhd hδ)⟩
  exact (hF _ hmem).comp ((coordScaleCLM p 0).analyticAt x)

/-- Integral Taylor remainder $R_{p, m}(F)(s, u)$ dividing out $u_p^{m + 1}$ along
coordinate $p$. -/
noncomputable def coordTaylorRem {r : ℕ} (p : Fin r) (m : ℕ)
    (F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ) : (Fin r → ℂ) × (Fin r → ℂ) → ℂ :=
  fun x ↦ ((m.factorial : ℂ)⁻¹) * ∫ τ in Set.Ioo (0 : ℝ) 1,
    (((1 - τ : ℝ) ^ m : ℝ) : ℂ) * coordPartialDeriv p (m + 1) F (coordScaleCLM p τ x)

private lemma analyticOnNhd_scaleIntegral {r : ℕ} (p : Fin r) (m : ℕ) {V : Set (Fin r → ℂ)}
    (hV : IsOpen V) {δ : ℝ} {H : (Fin r → ℂ) × (Fin r → ℂ) → ℂ}
    (hH : AnalyticOnNhd ℂ H (V ×ˢ unitCubeNhd r δ)) :
    AnalyticOnNhd ℂ
      (fun x ↦ ∫ τ in Set.Ioo (0 : ℝ) 1, (((1 - τ : ℝ) ^ m : ℝ) : ℂ) * H (coordScaleCLM p τ x))
      (V ×ˢ unitCubeNhd r δ) := by
  have hS_open : IsOpen (V ×ˢ unitCubeNhd r δ) := hV.prod (isOpen_unitCubeNhd r δ)
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ hS_open
  intro x₀ hx₀
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open x₀ hx₀
  have hcb : closedBall x₀ (ρ / 2) ⊆ V ×ˢ unitCubeNhd r δ :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hmap_mem : ∀ q ∈ closedBall x₀ (ρ / 2) ×ˢ Set.Icc (0 : ℝ) 1,
      coordScaleCLM p q.2 q.1 ∈ V ×ˢ unitCubeNhd r δ := fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ by
    rw [coordScaleCLM_apply]
    have hxS := hcb hx
    exact ⟨hxS.1,
      update_mem_unitCubeNhd hxS.2 p
        (smul_mem_unitIntervalNhd ((mem_unitCubeNhd_iff.mp hxS.2) p) hτ)⟩
  have hK_comp : IsCompact (closedBall x₀ (ρ / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ (ρ / 2)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    (hH.fderiv.continuousOn.comp (continuous_coordScale_apply p).continuousOn hmap_mem)
  have hc_w : Continuous (fun τ : ℝ ↦ (((1 - τ : ℝ) ^ m : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow m)
  have hG_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable
        (fun τ : ℝ ↦ (((1 - τ : ℝ) ^ m : ℝ) : ℂ) * H (coordScaleCLM p τ x))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [ball_mem_nhds x₀ (half_pos hρ_pos)] with x hx
    have h2 : ContinuousOn (fun τ : ℝ ↦ H (coordScaleCLM p τ x)) (Set.Ioo (0 : ℝ) 1) :=
      hH.continuousOn.comp
        ((continuous_coordScale_apply p).comp
          (continuous_const.prodMk continuous_id)).continuousOn
        fun τ hτ ↦ hmap_mem (x, τ) ⟨ball_subset_closedBall hx, Set.Ioo_subset_Icc_self hτ⟩
    exact (hc_w.continuousOn.mul h2).aestronglyMeasurable measurableSet_Ioo
  have hG_int : Integrable
      (fun τ : ℝ ↦ (((1 - τ : ℝ) ^ m : ℝ) : ℂ) * H (coordScaleCLM p τ x₀))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h2 : ContinuousOn (fun τ : ℝ ↦ H (coordScaleCLM p τ x₀)) (Set.Icc (0 : ℝ) 1) :=
      hH.continuousOn.comp
        ((continuous_coordScale_apply p).comp (continuous_const.prodMk continuous_id)).continuousOn
        fun τ hτ ↦ hmap_mem (x₀, τ) ⟨mem_closedBall_self (half_pos hρ_pos).le, hτ⟩
    exact (hc_w.continuousOn.mul h2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hG'_meas : AEStronglyMeasurable
      (fun τ : ℝ ↦ (((1 - τ : ℝ) ^ m : ℝ) : ℂ) •
        ((fderiv ℂ H (coordScaleCLM p τ x₀)).comp (coordScaleCLM p τ)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h2 : ContinuousOn (fun τ : ℝ ↦ fderiv ℂ H (coordScaleCLM p τ x₀)) (Set.Ioo (0 : ℝ) 1) :=
      hH.fderiv.continuousOn.comp
        ((continuous_coordScale_apply p).comp (continuous_const.prodMk continuous_id)).continuousOn
        fun τ hτ ↦ hmap_mem (x₀, τ)
          ⟨mem_closedBall_self (half_pos hρ_pos).le, Set.Ioo_subset_Icc_self hτ⟩
    exact (hc_w.continuousOn.smul
      (h2.clm_comp (continuous_coordScaleCLM p).continuousOn)).aestronglyMeasurable
      measurableSet_Ioo
  have hbound : ∀ᵐ τ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ x ∈ ball x₀ (ρ / 2),
      ‖(((1 - τ : ℝ) ^ m : ℝ) : ℂ) •
        ((fderiv ℂ H (coordScaleCLM p τ x)).comp (coordScaleCLM p τ))‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ x hx
    have hτ_icc := Set.Ioo_subset_Icc_self hτ
    have h1m : 0 ≤ (1 - τ) ^ m := pow_nonneg (by linarith [hτ.2]) _
    have h1m_le : (1 - τ) ^ m ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
    have hMx := hM (x, τ) ⟨ball_subset_closedBall hx, hτ_icc⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h1m]
    calc (1 - τ) ^ m * ‖(fderiv ℂ H (coordScaleCLM p τ x)).comp (coordScaleCLM p τ)‖
        ≤ 1 * (‖fderiv ℂ H (coordScaleCLM p τ x)‖ * ‖coordScaleCLM p τ‖) :=
          mul_le_mul h1m_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (M * 1) := by
          rw [one_mul, one_mul]
          exact mul_le_mul hMx (opNorm_coordScaleCLM_le_one p hτ_icc) (norm_nonneg _)
            ((norm_nonneg _).trans hMx)
      _ ≤ max M 0 := by rw [one_mul, mul_one]; exact le_max_left _ _
  have hbound_int : Integrable (fun _ : ℝ ↦ max M 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hdiff : ∀ᵐ τ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ x ∈ ball x₀ (ρ / 2),
      HasFDerivAt (fun y ↦ (((1 - τ : ℝ) ^ m : ℝ) : ℂ) * H (coordScaleCLM p τ y))
        ((((1 - τ : ℝ) ^ m : ℝ) : ℂ) •
          ((fderiv ℂ H (coordScaleCLM p τ x)).comp (coordScaleCLM p τ))) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ x hx
    have hxS := hmap_mem (x, τ) ⟨ball_subset_closedBall hx, Set.Ioo_subset_Icc_self hτ⟩
    exact (((hH _ hxS).differentiableAt.hasFDerivAt).comp x
      (coordScaleCLM p τ).hasFDerivAt).const_mul _
  have hasD := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (ball_mem_nhds x₀ (half_pos hρ_pos)) hG_meas hG_int hG'_meas hbound hbound_int hdiff
  exact hasD.differentiableAt.differentiableWithinAt

/-- Analyticity of the integral Taylor remainder `coordTaylorRem p m F`. -/
theorem analyticOnNhd_coordTaylorRem {r : ℕ} (p : Fin r) (m : ℕ) {V : Set (Fin r → ℂ)}
    (hV : IsOpen V) {δ : ℝ} {F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (V ×ˢ unitCubeNhd r δ)) :
    AnalyticOnNhd ℂ (coordTaylorRem p m F) (V ×ˢ unitCubeNhd r δ) := fun x hx ↦
  analyticAt_const.mul
    (analyticOnNhd_scaleIntegral p m hV (analyticOnNhd_coordPartialDeriv p (m + 1) hF) x hx)

/-- Order-$m$ Taylor expansion in coordinate $u_p$ with analytic integral remainder. -/
theorem coordTaylor_expansion {r : ℕ} (p : Fin r) (m : ℕ) {V : Set (Fin r → ℂ)} {δ : ℝ}
    {F : (Fin r → ℂ) × (Fin r → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F (V ×ˢ unitCubeNhd r δ))
    {x : (Fin r → ℂ) × (Fin r → ℂ)} (hx : x ∈ V ×ˢ unitCubeNhd r δ) :
    F x =
      (∑ k ∈ Finset.range (m + 1),
        ((k.factorial : ℂ)⁻¹) * coordEvalZero p (coordPartialDeriv p k F) x * (x.2 p) ^ k) +
      (x.2 p) ^ (m + 1) * coordTaylorRem p m F x := by
  have hpath_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      coordScaleCLM p τ x ∈ V ×ˢ unitCubeNhd r δ := fun τ hτ ↦ by
    rw [coordScaleCLM_apply]
    exact ⟨hx.1,
      update_mem_unitCubeNhd hx.2 p
        (smul_mem_unitIntervalNhd ((mem_unitCubeNhd_iff.mp hx.2) p) hτ)⟩
  have hpath_deriv : ∀ τ : ℝ,
      HasDerivAt (fun t : ℝ ↦ coordScaleCLM p t x) ((0 : Fin r → ℂ), Pi.single p (x.2 p)) τ := by
    intro τ
    have heq : (fun t : ℝ ↦ coordScaleCLM p t x) =
        fun t : ℝ ↦ (x.1, fun q ↦ if q = p then (t : ℂ) * x.2 p else x.2 q) := by
      ext t q
      · simp [coordScaleCLM_apply]
      · simp only [coordScaleCLM_apply]
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [hqp]
    rw [heq]
    refine (hasDerivAt_const τ x.1).prodMk (hasDerivAt_pi.mpr fun q ↦ ?_)
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, Pi.single_eq_same]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (x.2 q)
    · simp only [hqp, ↓reduceIte, Pi.single_eq_of_ne hqp]
      exact hasDerivAt_const τ (x.2 q)
  have hderiv_step : ∀ (k : ℕ) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun t : ℝ ↦ coordPartialDeriv p k F (coordScaleCLM p t x))
        (x.2 p * coordPartialDeriv p (k + 1) F (coordScaleCLM p τ x)) τ := by
    intro k τ hτ
    have hHk := analyticOnNhd_coordPartialDeriv p k hF _ (hpath_mem τ hτ)
    have hcomp := (hHk.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ
      (hpath_deriv τ)
    have hvec : ((0 : Fin r → ℂ), Pi.single p (x.2 p)) =
        x.2 p • ((0 : Fin r → ℂ), (Pi.single p (1 : ℂ) : Fin r → ℂ)) := by
      ext q
      · simp
      · by_cases hqp : q = p
        · subst hqp; simp
        · simp [Pi.single_eq_of_ne hqp]
    have hder : (fderiv ℂ (coordPartialDeriv p k F) (coordScaleCLM p τ x))
        ((0 : Fin r → ℂ), Pi.single p (x.2 p)) =
        x.2 p * coordPartialDeriv p (k + 1) F (coordScaleCLM p τ x) := by
      rw [hvec, map_smul, smul_eq_mul]; rfl
    exact hder ▸ hcomp
  have hcont_k : ∀ k : ℕ, ContinuousOn
      (fun t : ℝ ↦ coordPartialDeriv p k F (coordScaleCLM p t x)) (Set.Icc (0 : ℝ) 1) := fun k ↦
    (analyticOnNhd_coordPartialDeriv p k hF).continuousOn.comp
      ((continuous_coordScale_apply p).comp (continuous_const.prodMk continuous_id)).continuousOn
      hpath_mem
  have hIoo_eq : ∀ n : ℕ,
      (∫ τ in Set.Ioo (0 : ℝ) 1,
          (((1 - τ : ℝ) ^ n : ℝ) : ℂ) * coordPartialDeriv p (n + 1) F (coordScaleCLM p τ x)) =
        ∫ τ in (0 : ℝ)..1,
          (((1 - τ : ℝ) ^ n : ℝ) : ℂ) * coordPartialDeriv p (n + 1) F (coordScaleCLM p τ x) := by
    intro n
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    unfold coordTaylorRem
    rw [hIoo_eq 0]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one,
      Complex.ofReal_one, coordPartialDeriv]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ F (coordScaleCLM p t x))
      (f' := fun t : ℝ ↦ x.2 p * coordPartialDeriv p 1 F (coordScaleCLM p t x))
      (a := (0 : ℝ)) (b := 1)
      (fun τ hτ ↦ hderiv_step 0 τ (by simpa [Set.uIcc_of_le zero_le_one] using hτ))
      ((continuousOn_const.mul (hcont_k 1)).intervalIntegrable_of_Icc zero_le_one)
    have h1 : coordScaleCLM p 1 x = x := by rw [coordScaleCLM_apply]; simp
    have h0 : coordScaleCLM p 0 x = (x.1, Function.update x.2 p 0) := by
      rw [coordScaleCLM_apply]; simp
    rw [h1, h0] at hftc
    dsimp only [coordPartialDeriv] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [coordEvalZero_apply]
    linear_combination -hftc
  | succ m ih =>
    rw [ih]
    conv_rhs => rw [Finset.sum_range_succ, add_assoc]
    congr 1
    unfold coordTaylorRem
    rw [hIoo_eq m, hIoo_eq (m + 1)]
    let u : ℝ → ℂ := fun t ↦ ((((1 - t : ℝ) ^ (m + 1) : ℝ) : ℂ))
    let u' : ℝ → ℂ := fun t ↦ -((m + 1 : ℕ) : ℂ) * (((1 - t : ℝ) ^ m : ℝ) : ℂ)
    let v : ℝ → ℂ := fun t ↦ coordPartialDeriv p (m + 1) F (coordScaleCLM p t x)
    let v' : ℝ → ℂ := fun t ↦ x.2 p * coordPartialDeriv p (m + 2) F (coordScaleCLM p t x)
    have hu : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' τ) τ := fun τ _ ↦ by
      have hu_eq : u = fun t : ℝ ↦ (1 - (t : ℂ)) ^ (m + 1) := by
        ext t; simp [u]
      rw [hu_eq]
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) (-1 : ℂ) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_sub (1 : ℂ)
      convert hd1.pow (m + 1) using 1
      simp only [u']; push_cast; ring
    have hv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' τ) τ := fun τ hτ ↦
      hderiv_step (m + 1) τ (by simpa [Set.uIcc_of_le zero_le_one] using hτ)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul (hcont_k (m + 2))).intervalIntegrable_of_Icc zero_le_one)
    have h0 : coordScaleCLM p 0 x = (x.1, Function.update x.2 p 0) := by
      rw [coordScaleCLM_apply]; simp
    have hmul_v' : (∫ τ in (0 : ℝ)..1, u τ * v' τ) =
        x.2 p * ∫ τ in (0 : ℝ)..1,
          (((1 - τ : ℝ) ^ (m + 1) : ℝ) : ℂ) *
            coordPartialDeriv p (m + 2) F (coordScaleCLM p τ x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [u, v']; ring
    have hmul_u' : (∫ τ in (0 : ℝ)..1, u' τ * v τ) =
        -((m + 1 : ℕ) : ℂ) * ∫ τ in (0 : ℝ)..1,
          (((1 - τ : ℝ) ^ m : ℝ) : ℂ) * coordPartialDeriv p (m + 1) F (coordScaleCLM p τ x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [u', v]; ring
    have hv0 : v 0 = coordEvalZero p (coordPartialDeriv p (m + 1) F) x := by
      simp [v, h0, coordEvalZero_apply]
    rw [hmul_v', hmul_u', show u 1 = 0 by simp [u], show u 0 = 1 by simp [u], hv0, zero_mul,
      one_mul, zero_sub] at hibp
    have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [hfac, pow_succ]
    field_simp [hfac_ne, hm1_ne]
    linear_combination -((x.2 p) ^ (m + 1)) * hibp

/-- Substitutes prefix products of `y : Fin d → ℝ` into the block $[L, L + d)$ of `u : Fin r → ℂ`,
leaving all other coordinates unchanged. -/
def fillBlock {r : ℕ} (L d : ℕ) (u : Fin r → ℂ) (y : Fin d → ℝ) : Fin r → ℂ :=
  fun q ↦
    if h : L ≤ q.1 ∧ q.1 < L + d then
      ((∏ j ∈ Finset.Iic (⟨q.1 - L, by omega⟩ : Fin d), y j : ℝ) : ℂ)
    else u q

/-- Definitional characterization of `fillBlock`. -/
lemma fillBlock_def {r : ℕ} (L d : ℕ) (u : Fin r → ℂ) (y : Fin d → ℝ) (q : Fin r) :
    fillBlock L d u y q =
      if h : L ≤ q.1 ∧ q.1 < L + d then
        ((∏ j ∈ Finset.Iic (⟨q.1 - L, by omega⟩ : Fin d), y j : ℝ) : ℂ)
      else u q := by rfl

lemma fillBlock_mem_unitCubeNhd {r L d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Fin r → ℂ} (hu : u ∈ unitCubeNhd r δ) {y : Fin d → ℝ}
    (hy : ∀ j : Fin d, y j ∈ Set.Icc (0 : ℝ) 1) :
    fillBlock L d u y ∈ unitCubeNhd r δ := by
  refine mem_unitCubeNhd_iff.mpr fun q ↦ ?_
  rw [fillBlock_def]
  split_ifs with h
  · exact ofReal_mem_unitIntervalNhd hδ ⟨Finset.prod_nonneg fun j _ ↦ (hy j).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2)⟩
  · exact (mem_unitCubeNhd_iff.mp hu) q

private lemma continuous_fillBlock {r L d : ℕ} :
    Continuous (fun q : ((Fin r → ℂ) × (Fin r → ℂ)) × (Fin d → ℝ) ↦
      (q.1.1, fillBlock L d q.1.2 q.2)) := by
  refine Continuous.prodMk (continuous_fst.comp continuous_fst) (continuous_pi fun i ↦ ?_)
  simp only [fillBlock_def]
  split_ifs with h
  · exact Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun j _ ↦ (continuous_apply j).comp continuous_snd)
  · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)

private lemma continuousOn_unitCube_cpow {d : ℕ} (β : Fin d → ℂ) (j : Fin d) :
    ContinuousOn (fun y : Fin d → ℝ ↦ (y j : ℂ) ^ (β j - 1)) (unitCube d) := fun y hy ↦
  (ContinuousAt.comp (f := fun p : Fin d → ℝ ↦ p j)
    (Complex.continuousAt_ofReal_cpow_const (y j) (β j - 1)
      (Or.inr ((mem_unitCube_iff.mp hy) j).1.ne'))
    ((continuous_apply j).continuousAt (x := y))).continuousWithinAt

/-- Integrability of a cube-power integrand with holomorphic factor `G` on `unitCube d`. -/
theorem integrableOn_cubePower {r L d : ℕ} {V : Set (Fin r → ℂ)}
    {δ : ℝ} (hδ : 0 < δ) {β : Fin d → ℂ} (hβ : ∀ j : Fin d, 0 < (β j).re)
    {G : (Fin r → ℂ) × (Fin r → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G (V ×ˢ unitCubeNhd r δ))
    {x : (Fin r → ℂ) × (Fin r → ℂ)} (hx : x ∈ V ×ˢ unitCubeNhd r δ) :
    IntegrableOn
      (fun y : Fin d → ℝ ↦ (∏ j : Fin d, (y j : ℂ) ^ (β j - 1)) * G (x.1, fillBlock L d x.2 y))
      (unitCube d) := by
  let cubeIcc : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hfill_c : Continuous (fun y : Fin d → ℝ ↦ (x.1, fillBlock L d x.2 y)) :=
    (continuous_fillBlock (r := r) (L := L) (d := d)).comp (continuous_const.prodMk continuous_id)
  have hfill_m : ∀ y ∈ cubeIcc, (x.1, fillBlock L d x.2 y) ∈ V ×ˢ unitCubeNhd r δ := fun y hy ↦
    ⟨hx.1, fillBlock_mem_unitCubeNhd hδ hx.2 fun j ↦ hy j trivial⟩
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    (hG.continuousOn.comp hfill_c.continuousOn hfill_m)
  have hmeas : AEStronglyMeasurable
      (fun y : Fin d → ℝ ↦ (∏ j : Fin d, (y j : ℂ) ^ (β j - 1)) * G (x.1, fillBlock L d x.2 y))
      (volume.restrict (unitCube d)) :=
    ((continuousOn_finsetProd _ fun j _ ↦ continuousOn_unitCube_cpow β j).mul
      (hG.continuousOn.comp hfill_c.continuousOn fun y hy ↦
        hfill_m y fun j _ ↦
          Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j))).aestronglyMeasurable
      (measurableSet_unitCube d)
  have hdom : IntegrableOn (fun y : Fin d → ℝ ↦ max M 0 * ∏ j : Fin d, y j ^ ((β j).re - 1))
      (unitCube d) :=
    (integrableOn_unitCube_prod fun j ↦
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hβ j])).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy
  rw [norm_mul, norm_prod, mul_comm (max M 0)]
  have hprod_eq : (∏ j : Fin d, ‖(y j : ℂ) ^ (β j - 1)‖) = ∏ j : Fin d, y j ^ ((β j).re - 1) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ((mem_unitCube_iff.mp hy) j).1, Complex.sub_re,
        Complex.one_re]
  rw [hprod_eq]
  exact mul_le_mul_of_nonneg_left
    ((hM y fun j _ ↦ Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)).trans (le_max_left _ _))
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg ((mem_unitCube_iff.mp hy) j).1.le _)

/-- Analyticity of a parametric block cube-power integral when every affine exponent $\alpha_j(s)$
has strictly positive real part on $V$. -/
theorem analyticOnNhd_cubePowerIntegral {r L d : ℕ}
    {V : Set (Fin r → ℂ)} (hV : IsOpen V) {δ : ℝ} (hδ : 0 < δ)
    {α : Fin d → (Fin r → ℂ) → ℂ} {Lα : Fin d → (Fin r → ℂ) →L[ℂ] ℂ} {cα : Fin d → ℂ}
    (hα_eq : ∀ j s, α j s = Lα j s + cα j)
    (hα_pos : ∀ s ∈ V, ∀ j : Fin d, 0 < (α j s).re)
    {G : (Fin r → ℂ) × (Fin r → ℂ) → ℂ}
    (hG : AnalyticOnNhd ℂ G (V ×ˢ unitCubeNhd r δ)) :
    AnalyticOnNhd ℂ
      (fun x : (Fin r → ℂ) × (Fin r → ℂ) ↦
        ∫ y in unitCube d,
          (∏ j : Fin d, (y j : ℂ) ^ (α j x.1 - 1)) * G (x.1, fillBlock L d x.2 y))
      (V ×ˢ unitCubeNhd r δ) := by
  have hS_open : IsOpen (V ×ˢ unitCubeNhd r δ) := hV.prod (isOpen_unitCubeNhd r δ)
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ hS_open
  intro x₀ hx₀
  obtain ⟨ρ₀, hρ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hS_open x₀ hx₀
  let η₀ : ℝ :=
    if h : 0 < d then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun j : Fin d ↦ (α j x₀.1).re) / 4
    else 1
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    split_ifs with h
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun j : Fin d ↦ (α j x₀.1).re)
      rw [hj₀]; exact div_pos (hα_pos x₀.1 hx₀.1 j₀) (by norm_num)
    · exact zero_lt_one
  have hnhd_re : {x : (Fin r → ℂ) × (Fin r → ℂ) | ∀ j : Fin d, 2 * η₀ < (α j x.1).re} ∈ 𝓝 x₀ := by
    have hopen_re :
        IsOpen {x : (Fin r → ℂ) × (Fin r → ℂ) | ∀ j : Fin d, 2 * η₀ < (α j x.1).re} := by
      rw [show {x : (Fin r → ℂ) × (Fin r → ℂ) | ∀ j : Fin d, 2 * η₀ < (α j x.1).re} =
          ⋂ j : Fin d, {x | 2 * η₀ < (α j x.1).re} by ext x; simp]
      refine isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ?_
      have hc : Continuous (fun s : Fin r → ℂ ↦ (α j s).re) := by
        rw [show (fun s ↦ (α j s).re) = fun s ↦ (Lα j s + cα j).re from
          funext fun s ↦ by rw [hα_eq]]
        fun_prop
      exact hc.comp continuous_fst
    refine hopen_re.mem_nhds fun j ↦ ?_
    have hd_pos : 0 < d := Fin.pos j
    have h1 : η₀ = (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd_pos⟩⟩)
        fun i : Fin d ↦ (α i x₀.1).re) / 4 := by
      simp only [η₀, hd_pos, ↓reduceDIte]
    have hinf := Finset.inf'_le (f := fun i : Fin d ↦ (α i x₀.1).re) (Finset.mem_univ j)
    linarith
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp hnhd_re
  let ρ : ℝ := min (ρ₀ / 2) (ρ₁ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀_pos) (half_pos hρ₁_pos)
  have hcb_S : closedBall x₀ ρ ⊆ V ×ˢ unitCubeNhd r δ :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ₀_pos))).trans hball₀
  have hcb_re : ∀ x ∈ closedBall x₀ ρ, ∀ j : Fin d, 2 * η₀ < (α j x.1).re := fun x hx j ↦
    hball₁ (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hρ₁_pos)) hx) j
  let cubeIcc : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hfill_mem : ∀ q ∈ closedBall x₀ ρ ×ˢ cubeIcc,
      (q.1.1, fillBlock L d q.1.2 q.2) ∈ V ×ˢ unitCubeNhd r δ := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦
    ⟨(hcb_S hx).1, fillBlock_mem_unitCubeNhd hδ (hcb_S hx).2 fun j ↦ hy j trivial⟩
  have hK_comp : IsCompact (closedBall x₀ ρ ×ˢ cubeIcc) :=
    (isCompact_closedBall x₀ ρ).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn
    (hG.continuousOn.comp (continuous_fillBlock (r := r) (L := L) (d := d)).continuousOn hfill_mem)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn
    (hG.fderiv.continuousOn.comp
      (continuous_fillBlock (r := r) (L := L) (d := d)).continuousOn hfill_mem)
  let M : ℝ := max (max M₁ M₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hG_le : ∀ q ∈ closedBall x₀ ρ ×ˢ cubeIcc, ‖G (q.1.1, fillBlock L d q.1.2 q.2)‖ ≤ M :=
    fun q hq ↦ (hM₁ q hq).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hfG_le : ∀ q ∈ closedBall x₀ ρ ×ˢ cubeIcc,
      ‖fderiv ℂ G (q.1.1, fillBlock L d q.1.2 q.2)‖ ≤ M :=
    fun q hq ↦ (hM₂ q hq).trans ((le_max_right _ _).trans (le_max_left _ _))
  let Lfill : ((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ)).prod
      (ContinuousLinearMap.pi fun q ↦
        if L ≤ q.1 ∧ q.1 < L + d then 0
        else (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) q).comp
          (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin r → ℂ)))
  have hLfill_norm : ‖Lfill‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, Prod.norm_def, Prod.norm_def]
    refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right ‖x.1‖ ‖x.2‖))
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro q
    simp only [Lfill, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    split_ifs
    · simp
    · exact norm_le_pi_norm x.2 q
  have hfill_hasFDeriv : ∀ (y : Fin d → ℝ) (x : (Fin r → ℂ) × (Fin r → ℂ)),
      HasFDerivAt (fun z : (Fin r → ℂ) × (Fin r → ℂ) ↦ (z.1, fillBlock L d z.2 y)) Lfill x := by
    intro y x
    refine (hasFDerivAt_fst (𝕜 := ℂ)).prodMk (hasFDerivAt_pi.mpr fun q ↦ ?_)
    simp only [fillBlock_def]
    split_ifs with h
    · exact hasFDerivAt_const _ x
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) q).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin r → ℂ))).hasFDerivAt
  let P : (Fin r → ℂ) → (Fin d → ℝ) → ℂ := fun s y ↦ ∏ j : Fin d, (y j : ℂ) ^ (α j s - 1)
  let P' : (Fin r → ℂ) → (Fin d → ℝ) → (((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ℂ) := fun s y ↦
    ∑ j : Fin d,
      ((∏ i ∈ Finset.univ.erase j, (y i : ℂ) ^ (α i s - 1)) *
        ((y j : ℂ) ^ (α j s - 1) * ((Real.log (y j) : ℝ) : ℂ))) •
        ((Lα j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ)))
  let F : ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin d → ℝ) → ℂ := fun x y ↦
    P x.1 y * G (x.1, fillBlock L d x.2 y)
  let F' : ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin d → ℝ) →
      (((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ℂ) := fun x y ↦
    G (x.1, fillBlock L d x.2 y) • P' x.1 y +
      P x.1 y • ((fderiv ℂ G (x.1, fillBlock L d x.2 y)).comp Lfill)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (unitCube d)) := by
    filter_upwards [ball_mem_nhds x₀ hρ_pos] with x hx
    exact ((continuousOn_finsetProd _ fun j _ ↦ continuousOn_unitCube_cpow (fun i ↦ α i x.1) j).mul
      (hG.continuousOn.comp
        ((continuous_fillBlock (r := r) (L := L) (d := d)).comp
          (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ hfill_mem (x, y)
          ⟨ball_subset_closedBall hx,
            fun j _ ↦ Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)⟩)).aestronglyMeasurable
      (measurableSet_unitCube d)
  have hF_int : Integrable (F x₀) (volume.restrict (unitCube d)) :=
    integrableOn_cubePower hδ (fun j ↦ hα_pos x₀.1 hx₀.1 j) hG hx₀
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (unitCube d)) := by
    have hfill0 : Continuous (fun y : Fin d → ℝ ↦ (x₀.1, fillBlock L d x₀.2 y)) :=
      (continuous_fillBlock (r := r) (L := L) (d := d)).comp (continuous_const.prodMk continuous_id)
    have hmem0 : ∀ y ∈ unitCube d, (x₀.1, fillBlock L d x₀.2 y) ∈ V ×ˢ unitCubeNhd r δ :=
      fun y hy ↦ hfill_mem (x₀, y)
        ⟨mem_closedBall_self hρ_pos.le,
          fun j _ ↦ Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)⟩
    have hP'_cont : ContinuousOn (P' x₀.1) (unitCube d) := by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      have hc1 : ContinuousOn
          (fun y : Fin d → ℝ ↦
            (∏ i ∈ Finset.univ.erase j, (y i : ℂ) ^ (α i x₀.1 - 1)) *
              ((y j : ℂ) ^ (α j x₀.1 - 1) * ((Real.log (y j) : ℝ) : ℂ)))
          (unitCube d) :=
        ((continuousOn_finsetProd _ fun i _ ↦ continuousOn_unitCube_cpow (fun k ↦ α k x₀.1) i).mul
          ((continuousOn_unitCube_cpow (fun k ↦ α k x₀.1) j).mul
            (Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.log (continuous_apply j).continuousOn fun y hy ↦
                ((mem_unitCube_iff.mp hy) j).1.ne'))))
      exact hc1.smul (continuousOn_const (c := (Lα j).comp (ContinuousLinearMap.fst ℂ _ _)))
    exact (((hG.continuousOn.comp hfill0.continuousOn hmem0).smul hP'_cont).add
      ((continuousOn_finsetProd _ fun j _ ↦ continuousOn_unitCube_cpow (fun k ↦ α k x₀.1) j).smul
        ((hG.fderiv.continuousOn.comp hfill0.continuousOn hmem0).clm_comp
          continuousOn_const))).aestronglyMeasurable (measurableSet_unitCube d)
  let Cbound : ℝ := M * (∑ j : Fin d, ‖Lα j‖) * η₀⁻¹ + M
  let bound : (Fin d → ℝ) → ℝ := fun y ↦ Cbound * ∏ j : Fin d, y j ^ (η₀ - 1)
  have hbound_int : Integrable bound (volume.restrict (unitCube d)) :=
    (integrableOn_unitCube_prod fun _ ↦
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul Cbound
  have hbound_le : ∀ᵐ y ∂(volume.restrict (unitCube d)),
      ∀ x ∈ ball x₀ ρ, ‖F' x y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy x hx
    have hx_cb := ball_subset_closedBall hx
    have hy_icc : y ∈ cubeIcc := fun j _ ↦ Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)
    have hpow_le : ∀ j : Fin d, ‖(y j : ℂ) ^ (α j x.1 - 1)‖ ≤ y j ^ (η₀ - 1) := fun j ↦ by
      have hj := (mem_unitCube_iff.mp hy) j
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hj.1, Complex.sub_re, Complex.one_re]
      exact Real.rpow_le_rpow_of_exponent_ge hj.1 hj.2.le (by linarith [hcb_re x hx_cb j])
    have hP_le : ‖P x.1 y‖ ≤ ∏ j : Fin d, y j ^ (η₀ - 1) := by
      rw [show ‖P x.1 y‖ = ∏ j : Fin d, ‖(y j : ℂ) ^ (α j x.1 - 1)‖ from norm_prod _ _]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hpow_le j
    have hP'_le : ‖P' x.1 y‖ ≤ (∑ j : Fin d, ‖Lα j‖) * η₀⁻¹ * ∏ i : Fin d, y i ^ (η₀ - 1) := by
      calc ‖P' x.1 y‖
          ≤ ∑ j : Fin d, ‖((∏ i ∈ Finset.univ.erase j, (y i : ℂ) ^ (α i x.1 - 1)) *
              ((y j : ℂ) ^ (α j x.1 - 1) * ((Real.log (y j) : ℝ) : ℂ))) •
              ((Lα j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin d, (‖Lα j‖ * η₀⁻¹ * ∏ i : Fin d, y i ^ (η₀ - 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := (mem_unitCube_iff.mp hy) j
            rw [norm_smul, norm_mul, norm_mul, norm_prod,
              Complex.norm_cpow_eq_rpow_re_of_pos hj.1, Complex.sub_re, Complex.one_re,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hj.1.le hj.2.le)]
            have hfst_le :
                ‖(Lα j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ))‖ ≤ ‖Lα j‖ :=
              ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
                ((Lα j).le_opNorm v.1).trans
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            have herase_le := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
              (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hpow_le i
            have hlog_le : y j ^ ((α j x.1).re - 1) * (-Real.log (y j)) ≤
                y j ^ (η₀ - 1) * η₀⁻¹ := by
              have h1 := Real.rpow_le_rpow_of_exponent_ge hj.1 hj.2.le
                (by linarith [hcb_re x hx_cb j] : 2 * η₀ - 1 ≤ (α j x.1).re - 1)
              have hadd : y j ^ (2 * η₀ - 1) = y j ^ (η₀ - 1) * y j ^ η₀ := by
                rw [← Real.rpow_add hj.1]; congr 1; ring
              calc y j ^ ((α j x.1).re - 1) * (-Real.log (y j))
                  ≤ y j ^ (2 * η₀ - 1) * (-Real.log (y j)) :=
                    mul_le_mul_of_nonneg_right h1
                      (neg_nonneg.mpr (Real.log_nonpos hj.1.le hj.2.le))
                _ = y j ^ (η₀ - 1) * ((-Real.log (y j)) * y j ^ η₀) := by rw [hadd]; ring
                _ ≤ y j ^ (η₀ - 1) * η₀⁻¹ :=
                    mul_le_mul_of_nonneg_left (neg_log_mul_rpow_le' hj hη₀_pos)
                      (Real.rpow_nonneg hj.1.le _)
            have hsplit : (∏ i ∈ Finset.univ.erase j, y i ^ (η₀ - 1)) * (y j ^ (η₀ - 1) * η₀⁻¹) =
                η₀⁻¹ * ∏ i : Fin d, y i ^ (η₀ - 1) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ y i ^ (η₀ - 1)) (Finset.mem_univ j)]
              ring
            have herase_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, y i ^ (η₀ - 1) :=
              Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg ((mem_unitCube_iff.mp hy) i).1.le _
            calc (∏ i ∈ Finset.univ.erase j, ‖(y i : ℂ) ^ (α i x.1 - 1)‖) *
                  (y j ^ ((α j x.1).re - 1) * -Real.log (y j)) *
                  ‖(Lα j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ))‖
                ≤ ((∏ i ∈ Finset.univ.erase j, y i ^ (η₀ - 1)) * (y j ^ (η₀ - 1) * η₀⁻¹)) *
                  ‖Lα j‖ :=
                  mul_le_mul (mul_le_mul herase_le hlog_le
                    (mul_nonneg (Real.rpow_nonneg hj.1.le _)
                      (neg_nonneg.mpr (Real.log_nonpos hj.1.le hj.2.le)))
                    herase_nn) hfst_le (norm_nonneg _)
                    (mul_nonneg herase_nn (mul_nonneg (Real.rpow_nonneg hj.1.le _)
                      (inv_nonneg.mpr hη₀_pos.le)))
              _ = ‖Lα j‖ * η₀⁻¹ * ∏ i : Fin d, y i ^ (η₀ - 1) := by rw [hsplit]; ring
        _ = (∑ j : Fin d, ‖Lα j‖) * η₀⁻¹ * ∏ i : Fin d, y i ^ (η₀ - 1) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hprod_nn : 0 ≤ ∏ i : Fin d, y i ^ (η₀ - 1) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg ((mem_unitCube_iff.mp hy) i).1.le _
    calc ‖F' x y‖
        ≤ ‖G (x.1, fillBlock L d x.2 y) • P' x.1 y‖ +
            ‖P x.1 y • ((fderiv ℂ G (x.1, fillBlock L d x.2 y)).comp Lfill)‖ :=
          norm_add_le _ _
      _ ≤ M * ((∑ j : Fin d, ‖Lα j‖) * η₀⁻¹ * ∏ i : Fin d, y i ^ (η₀ - 1)) +
            (∏ i : Fin d, y i ^ (η₀ - 1)) * (M * 1) := by
          rw [norm_smul, norm_smul]
          gcongr
          · exact hG_le (x, y) ⟨hx_cb, hy_icc⟩
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hfG_le (x, y) ⟨hx_cb, hy_icc⟩) hLfill_norm (norm_nonneg _) hM_nn)
      _ = bound y := by dsimp [bound, Cbound]; ring
  have hdiff : ∀ᵐ y ∂(volume.restrict (unitCube d)),
      ∀ x ∈ ball x₀ ρ, HasFDerivAt (fun z ↦ F z y) (F' x y) x := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy x hx
    have hxS := hfill_mem (x, y)
      ⟨ball_subset_closedBall hx, fun j _ ↦ Set.Ioo_subset_Icc_self ((mem_unitCube_iff.mp hy) j)⟩
    have hdP : HasFDerivAt (fun z : (Fin r → ℂ) × (Fin r → ℂ) ↦ P z.1 y) (P' x.1 y) x := by
      have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
        (g := fun j (z : (Fin r → ℂ) × (Fin r → ℂ)) ↦ (y j : ℂ) ^ (α j z.1 - 1))
        (g' := fun j ↦
          ((y j : ℂ) ^ (α j x.1 - 1) * ((Real.log (y j) : ℝ) : ℂ)) •
            ((Lα j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ))))
        (x := x) fun j _ ↦ by
          have hj_pos : 0 < y j := ((mem_unitCube_iff.mp hy) j).1
          let Lfst : ((Fin r → ℂ) × (Fin r → ℂ)) →L[ℂ] ℂ :=
            (Lα j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ))
          have hd_lin : HasFDerivAt (fun z : (Fin r → ℂ) × (Fin r → ℂ) ↦ α j z.1 - 1) Lfst x := by
            rw [show (fun z : (Fin r → ℂ) × (Fin r → ℂ) ↦ α j z.1 - 1) =
                fun z ↦ Lfst z + (cα j - 1) by ext z; simp [Lfst, hα_eq, add_sub_assoc]]
            exact Lfst.hasFDerivAt.add_const (cα j - 1)
          have hd_cpow : HasDerivAt (fun w : ℂ ↦ (y j : ℂ) ^ w)
              ((y j : ℂ) ^ (α j x.1 - 1) * ((Real.log (y j) : ℝ) : ℂ)) (α j x.1 - 1) := by
            rw [Complex.ofReal_log hj_pos.le]
            simpa using (hasDerivAt_id (α j x.1 - 1)).const_cpow
              (Or.inl (Complex.ofReal_ne_zero.mpr hj_pos.ne'))
          exact hd_cpow.comp_hasFDerivAt x hd_lin
      convert hprod using 1
      apply ContinuousLinearMap.ext; intro v
      simp only [P', FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdG : HasFDerivAt (fun z ↦ G (z.1, fillBlock L d z.2 y))
        ((fderiv ℂ G (x.1, fillBlock L d x.2 y)).comp Lfill) x :=
      ((hG _ hxS).differentiableAt.hasFDerivAt).comp x (hfill_hasFDeriv y x)
    convert hdP.mul hdG using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [F', add_apply, smul_apply, smul_eq_mul]
    exact add_comm _ _
  have hasD := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (ball_mem_nhds x₀ hρ_pos) hF_meas hF_int hF'_meas hbound_le hbound_int hdiff
  exact hasD.differentiableAt.differentiableWithinAt

end HolomorphicTools

/-! ### 3. Block Factorization of `sigmaBasePoly` and `sigmaPhi` -/

section BlockFactorization

/-- Prefix product of `y` within the constant-`sigmaTailStart σ` block of `p`. -/
def blockProd {r : ℕ} (σ : Equiv.Perm (Fin r)) (y : Fin r → ℝ) (p : Fin r) : ℝ :=
  ∏ q ∈ (Finset.Iic p).filter (fun q ↦ sigmaTailStart σ q = sigmaTailStart σ p), y q

/-- Definitional characterization of `blockProd`. -/
lemma blockProd_def {r : ℕ} (σ : Equiv.Perm (Fin r)) (y : Fin r → ℝ) (p : Fin r) :
    blockProd σ y p =
      ∏ q ∈ (Finset.Iic p).filter (fun q ↦ sigmaTailStart σ q = sigmaTailStart σ p), y q := by
  rfl

private def blockMaxSet {r : ℕ} (σ : Equiv.Perm (Fin r)) (j i : Fin r) : Finset (Fin r) :=
  (Finset.Ico (sigmaPrefixMin σ j) (σ i)).filter fun p ↦
    ∀ q ∈ Finset.Ico (sigmaPrefixMin σ j) (σ i),
      sigmaTailStart σ q = sigmaTailStart σ p → q ≤ p

private def blockBasePoly {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) (u : Fin r → ℂ) : ℂ :=
  ∑ i ∈ Finset.Iic j, ∏ p ∈ blockMaxSet σ j i, u p

/-- Factored complex-analytic version of `sigmaPhi` expressed in block-prefix variables $u_p$. -/
noncomputable def blockPhi {r : ℕ} (σ : Equiv.Perm (Fin r))
    (x : (Fin r → ℂ) × (Fin r → ℂ)) : ℂ :=
  ∏ j : Fin r, (blockBasePoly σ j x.2) ^ (-x.1 j)

private lemma blockBasePoly_blockProd_eq {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r)
    (y : Fin r → ℝ) :
    blockBasePoly σ j (fun p ↦ (blockProd σ y p : ℂ)) = (sigmaBasePoly σ j y : ℂ) := by
  rw [blockBasePoly, sigmaBasePoly_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Complex.ofReal_prod]
  let S : Finset (Fin r) := Finset.Ico (sigmaPrefixMin σ j) (σ i)
  have hbi : (blockMaxSet σ j i).biUnion
      (fun p ↦ (Finset.Iic p).filter (fun q ↦ sigmaTailStart σ q = sigmaTailStart σ p)) = S := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨p, hp, hqp, ha⟩
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hmj_p : sigmaPrefixMin σ j ≤ p := (Finset.mem_Ico.mp hpS).1
      have htail_p : sigmaTailStart σ p ≤ j :=
        (sigmaPrefixMin_le_iff_sigmaTailStart_le σ j p).mp hmj_p
      have hmj_q : sigmaPrefixMin σ j ≤ q :=
        (sigmaPrefixMin_le_iff_sigmaTailStart_le σ j q).mpr (ha.symm ▸ htail_p)
      exact Finset.mem_Ico.mpr ⟨hmj_q, lt_of_le_of_lt hqp (Finset.mem_Ico.mp hpS).2⟩
    · intro hqS
      let fiber : Finset (Fin r) := S.filter (fun x ↦ sigmaTailStart σ x = sigmaTailStart σ q)
      have hne : fiber.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqS, rfl⟩⟩
      let p := fiber.max' hne
      have hp_mem : p ∈ fiber := Finset.max'_mem fiber hne
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
      have hpa : sigmaTailStart σ p = sigmaTailStart σ q := (Finset.mem_filter.mp hp_mem).2
      refine ⟨p, Finset.mem_filter.mpr ⟨hpS, fun x hxS hxa ↦ ?_⟩, ?_, hpa.symm⟩
      · exact Finset.le_max' fiber x (Finset.mem_filter.mpr ⟨hxS, hxa.trans hpa⟩)
      · exact Finset.le_max' fiber q (Finset.mem_filter.mpr ⟨hqS, rfl⟩)
  have hdisj : Set.PairwiseDisjoint (blockMaxSet σ j i : Set (Fin r))
      (fun p ↦ (Finset.Iic p).filter (fun q ↦ sigmaTailStart σ q = sigmaTailStart σ p)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    have ha : sigmaTailStart σ p₁ = sigmaTailStart σ p₂ :=
      ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
    have h12 : p₁ ≤ p₂ := (Finset.mem_filter.mp hp₂).2 p₁ (Finset.mem_filter.mp hp₁).1 ha
    have h21 : p₂ ≤ p₁ := (Finset.mem_filter.mp hp₁).2 p₂ (Finset.mem_filter.mp hp₂).1 ha.symm
    exact hne (le_antisymm h12 h21)
  rw [show Finset.Ico (sigmaPrefixMin σ j) (σ i) = S from rfl, ← hbi, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [blockProd_def, Complex.ofReal_prod]

/-- `blockPhi` recovers `sigmaPhi` upon substituting `blockProd`. -/
theorem blockPhi_blockProd_eq {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r → ℂ)
    (y : Fin r → ℝ) :
    blockPhi σ (s, fun p ↦ (blockProd σ y p : ℂ)) = sigmaPhi σ s y := by
  rw [blockPhi, sigmaPhi_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [blockBasePoly_blockProd_eq]

private lemma one_le_blockBasePoly_ofReal {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r)
    {u : Fin r → ℝ} (hu : ∀ p, 0 ≤ u p) :
    1 ≤ (blockBasePoly σ j (fun p ↦ (u p : ℂ))).re := by
  obtain ⟨i₀, hi₀j, hi₀eq⟩ := exists_sigmaPrefixMin_eq σ j
  have heq : (blockBasePoly σ j (fun p ↦ (u p : ℂ))).re =
      ∑ i ∈ Finset.Iic j, ∏ p ∈ blockMaxSet σ j i, u p := by
    rw [blockBasePoly, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [heq]
  have hterm : ∏ p ∈ blockMaxSet σ j i₀, u p = 1 := by
    have hempty : blockMaxSet σ j i₀ = ∅ := by
      simp [blockMaxSet, hi₀eq]
    rw [hempty, Finset.prod_empty]
  have hle := Finset.single_le_sum
    (f := fun i ↦ ∏ p ∈ blockMaxSet σ j i, u p)
    (fun _ _ ↦ Finset.prod_nonneg fun p _ ↦ hu p) (Finset.mem_Iic.mpr hi₀j)
  linarith

/-- `blockPhi σ` is complex-analytic on $\mathbb{C}^r \times \mathrm{unitCubeNhd}\,r\,\delta$
for some $\delta > 0$. -/
theorem exists_delta_blockPhi_analytic {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    ∃ δ : ℝ, 0 < δ ∧
      AnalyticOnNhd ℂ (blockPhi σ) (Set.univ ×ˢ unitCubeNhd r δ) := by
  let K : Set (Fin r → ℂ) := Set.univ.pi fun _ : Fin r ↦ Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc.image Complex.continuous_ofReal
  have hbp_cont : ∀ j : Fin r, Continuous (fun u : Fin r → ℂ ↦ (blockBasePoly σ j u).re) :=
    fun j ↦ Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
      continuous_finsetProd _ fun p _ ↦ continuous_apply p)
  have hU_open : IsOpen {u : Fin r → ℂ | ∀ j : Fin r, (1 / 2 : ℝ) < (blockBasePoly σ j u).re} := by
    have heq : {u : Fin r → ℂ | ∀ j : Fin r, (1 / 2 : ℝ) < (blockBasePoly σ j u).re} =
        ⋂ j : Fin r, {u | (1 / 2 : ℝ) < (blockBasePoly σ j u).re} := by ext u; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (hbp_cont j)
  have hK_sub : K ⊆ {u : Fin r → ℂ | ∀ j : Fin r, (1 / 2 : ℝ) < (blockBasePoly σ j u).re} := by
    intro u hu j
    have hex : ∀ p : Fin r, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ (t : ℂ) = u p :=
      fun p ↦ hu p trivial
    choose t ht hteq using hex
    have hu_eq : u = fun p ↦ (t p : ℂ) := funext fun p ↦ (hteq p).symm
    rw [hu_eq]
    have h1 := one_le_blockBasePoly_ofReal σ j fun p ↦ (ht p).1
    linarith
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx_U : ∀ j : Fin r, (1 / 2 : ℝ) < (blockBasePoly σ j x.2).re := by
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    have hex : ∀ p : Fin r, ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖x.2 p - (t : ℂ)‖ < δ :=
      fun p ↦ mem_unitIntervalNhd_iff.mp ((mem_unitCubeNhd_iff.mp hx.2) p)
    choose t ht htdist using hex
    refine ⟨fun p ↦ (t p : ℂ), fun p _ ↦ ⟨t p, ht p, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hδ_pos]
    intro p
    simpa [dist_eq_norm] using htdist p
  have hbp_an : ∀ j : Fin r, AnalyticAt ℂ (fun z : (Fin r → ℂ) × (Fin r → ℂ) ↦
      blockBasePoly σ j z.2) x := fun j ↦ by
    unfold blockBasePoly
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_prod _ fun p _ ↦
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) p).comp
        (ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin r → ℂ))).analyticAt x
  unfold blockPhi
  refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
  have hs_an : AnalyticAt ℂ (fun z : (Fin r → ℂ) × (Fin r → ℂ) ↦ -z.1 j) x :=
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) j).comp
      (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ))).analyticAt x).neg
  have hslit : blockBasePoly σ j x.2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hx_U j]))
  exact (hbp_an j).cpow hs_an hslit

end BlockFactorization

end Papers.arxiv_2111_15062
