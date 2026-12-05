module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Welch bounds
   with Applications", arXiv:2109.09296, https://arxiv.org/abs/2109.09296, DOI:
   https://doi.org/10.4134/CKMS.c220200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2109_09296.PackingBounds
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exponential Packing Bound (`arXiv:2109.09296v1`)

Formalization of Theorem 2.19(iv) (`\label{LEVENSTEINBOUND}`, `CONTINUOUS.tex:548-551`), the
exponential lower bound on maximum coherence: for `n` unit vectors `τ₁, ..., τₙ` in `𝕜^d`
(`2 ≤ d`, `2 ≤ n`),
`1 - 2 * n ^ (-1 / (d - 1)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Finset InnerProductSpace
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2109_09296

section ExponentialBound

/-- Every finite family of unit vectors in `𝕜^d` (`[RCLike 𝕜]`) embeds isometrically into `ℂ^d`,
preserving norms and magnitudes of inner products. -/
private lemma exists_complex_isometric_vectors {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) (hnorm : ∀ j, ‖τ j‖ = 1) :
    ∃ σ : Fin n → EuclideanSpace ℂ (Fin d),
      (∀ j, ‖σ j‖ = 1) ∧ ∀ j k, ‖⟪σ j, σ k⟫_ℂ‖ = ‖⟪τ j, τ k⟫_𝕜‖ := by
  rcases finrank_real_rclike_cases 𝕜 with hfr1 | hfr2
  · have him_zero : ∀ z : 𝕜, RCLike.im z = 0 := by
      intro z
      by_contra hne
      have hli : LinearIndependent ℝ ![(1 : 𝕜), z] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Algebra.smul_def, mul_one, RCLike.algebraMap_eq_ofReal] at hg
        have him := congrArg RCLike.im hg
        simp only [map_add, RCLike.ofReal_im, zero_add, RCLike.mul_im, RCLike.ofReal_re,
          zero_mul, add_zero, map_zero] at him
        have hg1 : g 1 = 0 := (mul_eq_zero.mp him).resolve_right hne
        have hre := congrArg RCLike.re hg
        simp only [hg1, RCLike.ofReal_zero, zero_mul, add_zero, RCLike.ofReal_re] at hre
        intro i; fin_cases i <;> simp [hre, hg1]
      have hle := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hle
      omega
    have hre_eq : ∀ z : 𝕜, algebraMap ℝ 𝕜 (RCLike.re z) = z := fun z ↦ by
      have h := RCLike.re_add_im z
      rw [him_zero z, RCLike.ofReal_zero, zero_mul, add_zero,
        ← RCLike.algebraMap_eq_ofReal] at h
      exact h
    have hre_ofReal : ∀ z : 𝕜, ((RCLike.re z : ℝ) : 𝕜) = z := fun z ↦ by
      rw [← RCLike.algebraMap_eq_ofReal]; exact hre_eq z
    refine ⟨fun j ↦ WithLp.toLp 2 fun i : Fin d ↦ (RCLike.re (τ j i) : ℂ), ?_, ?_⟩
    · intro j
      rw [EuclideanSpace.norm_eq, ← hnorm j, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ‖(RCLike.re (τ j i) : ℂ)‖ = ‖τ j i‖ := by
        calc ‖(RCLike.re (τ j i) : ℂ)‖ = ‖algebraMap ℝ 𝕜 (RCLike.re (τ j i))‖ := by
              simp [norm_algebraMap']
          _ = ‖τ j i‖ := by rw [hre_eq]
      rw [h1]
    · intro j k
      have hinner : ⟪(WithLp.toLp 2 fun i : Fin d ↦ (RCLike.re (τ j i) : ℂ) :
            EuclideanSpace ℂ (Fin d)),
          WithLp.toLp 2 fun i : Fin d ↦ (RCLike.re (τ k i) : ℂ)⟫_ℂ =
          (RCLike.re ⟪τ j, τ k⟫_𝕜 : ℂ) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, map_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, Complex.conj_ofReal]
        conv_rhs =>
          rw [← hre_ofReal (τ j i), ← hre_ofReal (τ k i),
            RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        simp [mul_comm]
      rw [hinner]
      calc ‖(RCLike.re ⟪τ j, τ k⟫_𝕜 : ℂ)‖ = ‖algebraMap ℝ 𝕜 (RCLike.re ⟪τ j, τ k⟫_𝕜)‖ := by
            simp [norm_algebraMap']
        _ = ‖⟪τ j, τ k⟫_𝕜‖ := by rw [hre_eq]
  · have hI_ne : (RCLike.I : 𝕜) ≠ 0 := by
      intro hI0
      have hspan : Submodule.span ℝ ({(1 : 𝕜)} : Set 𝕜) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        have h := RCLike.re_add_im z
        rw [hI0, mul_zero, add_zero, ← RCLike.algebraMap_eq_ofReal] at h
        rw [← h, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hle : Module.finrank ℝ 𝕜 ≤ 1 := by
        calc Module.finrank ℝ 𝕜 = Module.finrank ℝ (⊤ : Submodule ℝ 𝕜) :=
              (finrank_top ℝ 𝕜).symm
          _ = Module.finrank ℝ (Submodule.span ℝ ({(1 : 𝕜)} : Set 𝕜)) := by rw [hspan]
          _ ≤ ({(1 : 𝕜)} : Set 𝕜).toFinset.card := finrank_span_le_card _
          _ = 1 := by simp
      omega
    let φ : 𝕜 → ℂ := fun z ↦ ⟨RCLike.re z, RCLike.im z⟩
    have hφ_norm : ∀ z : 𝕜, ‖φ z‖ = ‖z‖ := by
      intro z
      have h1 : ‖φ z‖ ^ 2 = ‖z‖ ^ 2 := by
        calc ‖φ z‖ ^ 2 = Complex.normSq (φ z) := (Complex.normSq_eq_norm_sq _).symm
          _ = RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z := by
                simp [Complex.normSq_apply, φ]
          _ = RCLike.normSq z := (RCLike.normSq_apply z).symm
          _ = ‖z‖ ^ 2 := RCLike.normSq_eq_def' z
      nlinarith [norm_nonneg (φ z), norm_nonneg z]
    refine ⟨fun j ↦ WithLp.toLp 2 fun i : Fin d ↦ φ (τ j i), ?_, ?_⟩
    · intro j
      rw [EuclideanSpace.norm_eq, ← hnorm j, EuclideanSpace.norm_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ_norm]
    · intro j k
      have hinner : ⟪(WithLp.toLp 2 fun i : Fin d ↦ φ (τ j i) : EuclideanSpace ℂ (Fin d)),
          WithLp.toLp 2 fun i : Fin d ↦ φ (τ k i)⟫_ℂ = φ ⟪τ j, τ k⟫_𝕜 := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ext_iff]
        simp [φ, RCLike.inner_apply, RCLike.mul_re, RCLike.mul_im, RCLike.conj_re,
          RCLike.conj_im, mul_comm]
      rw [hinner, hφ_norm]

/-- Projective open cone `{ x ∈ ℂ^d | ‖x‖ < 1 ∧ c * ‖x‖ < ‖⟪x, v⟫_ℂ‖ }`. -/
private def projCone {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    Set (EuclideanSpace ℂ (Fin d)) :=
  { x | ‖x‖ < 1 ∧ c * ‖x‖ < ‖⟪x, v⟫_ℂ‖ }

private lemma projCone_isOpen {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    IsOpen (projCone c v) := by
  dsimp only [projCone]
  rw [Set.ofPred_and]
  have hnorm_cont : Continuous (fun x : EuclideanSpace ℂ (Fin d) ↦ ‖x‖) := continuous_norm
  refine IsOpen.inter (isOpen_lt hnorm_cont continuous_const) ?_
  have hinner_cont : Continuous (fun x : EuclideanSpace ℂ (Fin d) ↦ ⟪x, v⟫_ℂ) :=
    continuous_id.inner continuous_const
  have hnorm_inner_cont : Continuous (fun x : EuclideanSpace ℂ (Fin d) ↦ ‖⟪x, v⟫_ℂ‖) :=
    hinner_cont.norm
  exact isOpen_lt (continuous_const.mul hnorm_cont) hnorm_inner_cont

private lemma projCone_subset_ball {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    projCone c v ⊆ Metric.ball 0 1 := fun x hx ↦ by
  simpa [Metric.mem_ball, dist_zero_right] using hx.1

/-- If `‖⟪u, v⟫_ℂ‖ ≤ 2 * c ^ 2 - 1` (`0 < c < 1`), then `projCone c u` and `projCone c v` are
disjoint. -/
private lemma projCone_disjoint {d : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {u v : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ‖⟪u, v⟫_ℂ‖ ≤ 2 * c ^ 2 - 1) :
    Disjoint (projCone c u) (projCone c v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  have hx_pos : 0 < ‖x‖ := by
    have : 0 ≤ c * ‖x‖ := mul_nonneg hc0.le (norm_nonneg x)
    have : 0 < ‖⟪x, u⟫_ℂ‖ := lt_of_le_of_lt this hxu.2
    by_contra h0
    have hx0 : x = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
    simp [hx0] at this
  let w : EuclideanSpace ℂ (Fin d) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  set a : ℝ := ‖⟪w, u⟫_ℂ‖
  set b : ℝ := ‖⟪w, v⟫_ℂ‖
  have ha_gt : c < a := by
    have h1 : ⟪w, u⟫_ℂ = ((‖x‖⁻¹ : ℝ) : ℂ) * ⟪x, u⟫_ℂ := by
      dsimp only [w]
      rw [inner_smul_left, Complex.conj_ofReal]
    rw [show a = ‖⟪w, u⟫_ℂ‖ from rfl, h1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_eq_div, lt_div_iff₀ hx_pos]
    simpa [mul_comm] using hxu.2
  have hb_gt : c < b := by
    have h1 : ⟪w, v⟫_ℂ = ((‖x‖⁻¹ : ℝ) : ℂ) * ⟪x, v⟫_ℂ := by
      dsimp only [w]
      rw [inner_smul_left, Complex.conj_ofReal]
    rw [show b = ‖⟪w, v⟫_ℂ‖ from rfl, h1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_eq_div, lt_div_iff₀ hx_pos]
    simpa [mul_comm] using hxv.2
  have ha_le : a ≤ 1 := by
    simpa [hw_norm, hu] using norm_inner_le_norm w u
  have hb_le : b ≤ 1 := by
    simpa [hw_norm, hv] using norm_inner_le_norm w v
  have ha_pos : 0 < a := lt_trans hc0 ha_gt
  have hb_pos : 0 < b := lt_trans hc0 hb_gt
  let ω₁ : ℂ := ⟪w, u⟫_ℂ / (a : ℂ)
  let ω₂ : ℂ := ⟪w, v⟫_ℂ / (b : ℂ)
  have hω₁ : ‖ω₁‖ = 1 := by
    dsimp only [ω₁]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
      div_self (show a ≠ 0 from ha_pos.ne')]
  have hω₂ : ‖ω₂‖ = 1 := by
    dsimp only [ω₂]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
      div_self (show b ≠ 0 from hb_pos.ne')]
  let r₁ : EuclideanSpace ℂ (Fin d) := u - (ω₁ * (a : ℂ)) • w
  let r₂ : EuclideanSpace ℂ (Fin d) := v - (ω₂ * (b : ℂ)) • w
  have hr₁_orth : ⟪w, r₁⟫_ℂ = 0 := by
    simp [r₁, inner_sub_right, inner_smul_right, hw_norm, ω₁, div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr ha_pos.ne')]
  have hr₂_orth : ⟪w, r₂⟫_ℂ = 0 := by
    simp [r₂, inner_sub_right, inner_smul_right, hw_norm, ω₂, div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hb_pos.ne')]
  have hr₁_norm : ‖r₁‖ ^ 2 = 1 - a ^ 2 := by
    have h1 : ‖u‖ ^ 2 = ‖r₁ + (ω₁ * (a : ℂ)) • w‖ ^ 2 := by simp [r₁]
    rw [hu, one_pow, norm_add_sq_real] at h1
    have horth : ⟪r₁, (ω₁ * (a : ℂ)) • w⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hr₁_orth, map_zero, mul_zero]
    have hre0 : ⟪r₁, (ω₁ * (a : ℂ)) • w⟫_ℝ = 0 := by
      have hre : ⟪r₁, (ω₁ * (a : ℂ)) • w⟫_ℝ = (⟪r₁, (ω₁ * (a : ℂ)) • w⟫_ℂ).re := by
        simp [PiLp.inner_apply, Complex.re_sum]
      rw [hre, horth, Complex.zero_re]
    rw [hre0, mul_zero, add_zero, norm_smul, norm_mul,
      hω₁, one_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, hw_norm, mul_one] at h1
    linarith
  have hr₂_norm : ‖r₂‖ ^ 2 = 1 - b ^ 2 := by
    have h1 : ‖v‖ ^ 2 = ‖r₂ + (ω₂ * (b : ℂ)) • w‖ ^ 2 := by simp [r₂]
    rw [hv, one_pow, norm_add_sq_real] at h1
    have horth : ⟪r₂, (ω₂ * (b : ℂ)) • w⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hr₂_orth, map_zero, mul_zero]
    have hre0 : ⟪r₂, (ω₂ * (b : ℂ)) • w⟫_ℝ = 0 := by
      have hre : ⟪r₂, (ω₂ * (b : ℂ)) • w⟫_ℝ = (⟪r₂, (ω₂ * (b : ℂ)) • w⟫_ℂ).re := by
        simp [PiLp.inner_apply, Complex.re_sum]
      rw [hre, horth, Complex.zero_re]
    rw [hre0, mul_zero, add_zero, norm_smul, norm_mul,
      hω₂, one_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, hw_norm, mul_one] at h1
    linarith
  have hdecomp : ⟪u, v⟫_ℂ = star ω₁ * ω₂ * ((a * b : ℝ) : ℂ) + ⟪r₁, r₂⟫_ℂ := by
    have hu_eq : u = r₁ + (ω₁ * (a : ℂ)) • w := by simp [r₁]
    have hv_eq : v = r₂ + (ω₂ * (b : ℂ)) • w := by simp [r₂]
    conv_lhs => rw [hu_eq, hv_eq]
    rw [inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪r₁, (ω₂ * (b : ℂ)) • w⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hr₁_orth, map_zero, mul_zero]
    have h2 : ⟪(ω₁ * (a : ℂ)) • w, r₂⟫_ℂ = 0 := by
      rw [inner_smul_left, hr₂_orth, mul_zero]
    have h3 : ⟪(ω₁ * (a : ℂ)) • w, (ω₂ * (b : ℂ)) • w⟫_ℂ =
        star ω₁ * ω₂ * ((a * b : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hw_norm]
      simp [Complex.conj_ofReal]
      ring
    rw [h1, h2, h3]
    ring
  have hcs : ‖⟪r₁, r₂⟫_ℂ‖ ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
    calc ‖⟪r₁, r₂⟫_ℂ‖ ≤ ‖r₁‖ * ‖r₂‖ := norm_inner_le_norm r₁ r₂
      _ = Real.sqrt (‖r₁‖ ^ 2) * Real.sqrt (‖r₂‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg r₁), Real.sqrt_sq (norm_nonneg r₂)]
      _ = Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by rw [hr₁_norm, hr₂_norm]
  have hlower : a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) ≤ ‖⟪u, v⟫_ℂ‖ := by
    have htri := norm_sub_norm_le (star ω₁ * ω₂ * ((a * b : ℝ) : ℂ)) (-⟪r₁, r₂⟫_ℂ)
    rw [sub_neg_eq_add, ← hdecomp, norm_neg, norm_mul, norm_mul, norm_star, hω₁, hω₂,
      one_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg ha_pos.le hb_pos.le)] at htri
    linarith
  have hsqrt_lt : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) < 1 - c ^ 2 := by
    have h1 : Real.sqrt (1 - a ^ 2) < Real.sqrt (1 - c ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    have h2 : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - c ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h4 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    calc Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)
        ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - c ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ < Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) :=
          mul_lt_mul_of_pos_right h1 h4
      _ = 1 - c ^ 2 := Real.mul_self_sqrt (by nlinarith)
  have hab_gt : c ^ 2 < a * b := by nlinarith
  linarith

/-- Householder unitary transformation mapping a unit vector `u` to a unit vector `v` in `ℂ^d`. -/
private lemma exists_householder_unitary {d : ℕ}
    {u v : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d),
      U u = v ∧ ∀ x y, ‖⟪U x, U y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  let z : ℂ := ⟪u, v⟫_ℂ
  let ω : ℂ := if z = 0 then 1 else - (star z) / (‖z‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hz
    · simp
    · rw [norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hzu_real : (⟪u, ω • v⟫_ℂ).re ≤ 0 ∧ (⟪u, ω • v⟫_ℂ).im = 0 := by
    rw [inner_smul_right]
    dsimp only [ω, z]
    split_ifs with hz
    · simp [hz]
    · have h1 : -star ⟪u, v⟫_ℂ / (‖⟪u, v⟫_ℂ‖ : ℂ) * ⟪u, v⟫_ℂ = -(‖⟪u, v⟫_ℂ‖ : ℂ) := by
        rw [neg_div, neg_mul, div_mul_eq_mul_div, mul_comm (star ⟪u, v⟫_ℂ), Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      rw [h1]
      simp [norm_nonneg]
  let w : EuclideanSpace ℂ (Fin d) := u - ω • v
  have hw_sq : ‖w‖ ^ 2 = 2 - 2 * (⟪u, ω • v⟫_ℂ).re := by
    dsimp only [w]
    have hre : ⟪u, ω • v⟫_ℝ = (⟪u, ω • v⟫_ℂ).re := by
      simp [PiLp.inner_apply, Complex.re_sum]
    rw [norm_sub_sq_real, hu, norm_smul, hω_norm, one_mul, hv, hre]
    ring
  have hw_pos : 0 < ‖w‖ ^ 2 := by linarith [hzu_real.1]
  have hw_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hwu : (2 : ℂ) * ⟪w, u⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪w, u⟫_ℂ = 1 - star (⟪u, ω • v⟫_ℂ) := by
      simp [w, inner_sub_left, inner_self_eq_norm_sq_to_K, hu, inner_conj_symm]
    rw [h1, Complex.ext_iff]
    constructor
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re,
        Complex.one_re, Complex.star_def, Complex.conj_re, zero_mul, sub_zero,
        Complex.ofReal_re, hw_sq]
      ring
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_im,
        Complex.one_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im, hzu_real.2]
      ring
  let H : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    { toFun := fun x ↦ x - ((2 : ℂ) * ⟪w, x⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ)) • w
      map_add' := fun x y ↦ by
        simp only [inner_add_right, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, RingHom.id_apply]
        have h1 : (2 : ℂ) * (c * ⟪w, x⟫_ℂ) / ((‖w‖ ^ 2 : ℝ) : ℂ) =
            c * ((2 : ℂ) * ⟪w, x⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ)) := by ring
        rw [h1, mul_smul, ← smul_sub] }
  have hH_inner : ∀ x y, ⟪H x, H y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    dsimp only [H, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have hww : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    have hconj : (starRingEnd ℂ) ((2 : ℂ) * ⟪w, x⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ)) =
        (2 : ℂ) * ⟪x, w⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_conj_symm, Complex.conj_ofNat]
    rw [hww, hconj]
    field_simp [hw_ne]
    ring
  have hH_norm : ∀ x, ‖H x‖ = ‖x‖ := by
    intro x
    have h1 : ‖H x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hHxx : ⟪H x, H x⟫_ℂ = ((‖H x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
      have hre := congrArg Complex.re (hH_inner x x)
      rw [hHxx, hxx, Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    nlinarith [norm_nonneg (H x), norm_nonneg x]
  have hH_u : H u = ω • v := by
    dsimp only [H, LinearMap.coe_mk, AddHom.coe_mk, w]
    rw [hwu, div_self hw_ne, one_smul]
    abel
  let Uℂ : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    { toLinearMap := (star ω) • H
      norm_map' := fun x ↦ by
        simp [norm_smul, hω_norm, hH_norm] }
  have hU_surj : Function.Surjective Uℂ := by
    intro y
    refine ⟨ω • H y, ?_⟩
    dsimp only [Uℂ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    rw [map_smul, smul_smul, mul_comm (star ω), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one, one_smul]
    dsimp only [H, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [inner_sub_right, inner_smul_right]
    have hww : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hww]
    have h2 : (2 : ℂ) * (⟪w, y⟫_ℂ - (2 : ℂ) * ⟪w, y⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ) *
        ((‖w‖ ^ 2 : ℝ) : ℂ)) / ((‖w‖ ^ 2 : ℝ) : ℂ) =
        -((2 : ℂ) * ⟪w, y⟫_ℂ / ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
      field_simp [hw_ne]
      ring
    rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let Eℂ := LinearIsometryEquiv.ofSurjective Uℂ hU_surj
  let Eℝ : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    { toLinearEquiv := Eℂ.toLinearEquiv.restrictScalars ℝ
      norm_map' := Eℂ.norm_map }
  refine ⟨Eℝ, ?_, ?_⟩
  · change (star ω) • H u = v
    rw [hH_u, smul_smul, mul_comm (star ω), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one, one_smul]
  · intro x y
    change ‖⟪(star ω) • H x, (star ω) • H y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖
    rw [inner_smul_left, inner_smul_right, hH_inner]
    change ‖star (star ω) * (star ω * ⟪x, y⟫_ℂ)‖ = ‖⟪x, y⟫_ℂ‖
    rw [star_star, norm_mul, norm_mul, norm_star, hω_norm, one_mul, one_mul]

/-- Exact 1D radial integral `∫ r in Ioc 0 1, r * (1 - r ^ 2) ^ m = 1 / (2 * (m + 1))`. -/
private lemma radial_beta_integral (m : ℕ) :
    ∫ r in Ioc (0 : ℝ) 1, r * (1 - r ^ 2) ^ m = 1 / (2 * ((m : ℝ) + 1)) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun r ↦ -((2 * ((m : ℝ) + 1))⁻¹ * (1 - r ^ 2) ^ (m + 1))
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r * (1 - r ^ 2) ^ m) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ m * (-2 * r)) r :=
      h1.pow (m + 1)
    have h3 : HasDerivAt F
        (-((2 * ((m : ℝ) + 1))⁻¹ * (((m + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ m * (-2 * r)))) r :=
      (HasDerivAt.const_mul (2 * ((m : ℝ) + 1))⁻¹ h2).neg
    have hne : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
    convert h3 using 1
    push_cast
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow m)).intervalIntegrable 0 1)]
  dsimp only [F]
  have hne : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [one_pow, sub_self, zero_pow two_ne_zero, sub_zero,
    zero_pow (Nat.succ_ne_zero m), mul_zero, neg_zero, zero_sub, neg_neg]
  field_simp [hne]

/-- Exact 1D truncated radial integral over `(0, 1)` split at `c ∈ (0, 1)`:
`∫ r in Ioc 0 1,
  r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m = (1 - c ^ 2) ^ m / (2 * (m + 1))`. -/
private lemma radial_cone_integral (m : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ r in Ioc (0 : ℝ) 1,
      r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m =
    (1 - c ^ 2) ^ m / (2 * ((m : ℝ) + 1)) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hint_cont : Continuous (fun r : ℝ ↦
      r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m) :=
    continuous_id.mul (((continuous_const.sub (continuous_pow 2)).min
      (continuous_const.mul (continuous_pow 2))).pow m)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_cont.intervalIntegrable 0 c) (hint_cont.intervalIntegrable c 1)]
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hm1_ne : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
  have hpart1 :
      ∫ r in (0 : ℝ)..c, r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m =
        (1 - c ^ 2) ^ m * c ^ 2 / (2 * ((m : ℝ) + 1)) := by
    have hcongr : EqOn
        (fun r : ℝ ↦ r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m)
        (fun r : ℝ ↦ (((1 - c ^ 2) / c ^ 2) ^ m) * r ^ (2 * m + 1))
        (uIcc (0 : ℝ) c) := by
      intro r hr
      rw [uIcc_of_le hc0.le] at hr
      have hr2 : r ^ 2 ≤ c ^ 2 := by nlinarith [hr.1, hr.2]
      have hmin : min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2) =
          ((1 - c ^ 2) / c ^ 2) * r ^ 2 := by
        apply min_eq_right
        rw [div_mul_eq_mul_div, div_le_iff₀ hc2_pos]
        nlinarith
      dsimp only
      rw [hmin, mul_pow, ← pow_mul]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let F1 : ℝ → ℝ
      := fun r ↦ (2 * ((m : ℝ) + 1))⁻¹ * ((((1 - c ^ 2) / c ^ 2) ^ m) * r ^ (2 * m + 2))
    have hderiv1 : ∀ r ∈ uIcc (0 : ℝ) c,
        HasDerivAt F1 ((((1 - c ^ 2) / c ^ 2) ^ m) * r ^ (2 * m + 1)) r := by
      intro r _
      have hp := HasDerivAt.const_mul (((1 - c ^ 2) / c ^ 2) ^ m) (hasDerivAt_pow (2 * m + 2) r)
      have hd := HasDerivAt.const_mul (2 * ((m : ℝ) + 1))⁻¹ hp
      convert hd using 1
      push_cast
      have h2m : (2 : ℝ) * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by ring
      rw [h2m]
      field_simp [hm1_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1
      ((continuous_const.mul (continuous_pow (2 * m + 1))).intervalIntegrable 0 c)]
    dsimp only [F1]
    rw [zero_pow (by omega), mul_zero, mul_zero, sub_zero, div_pow, pow_add, ← pow_mul]
    field_simp [hc2_pos.ne', hm1_ne]
  have hpart2 :
      ∫ r in c..(1 : ℝ), r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m =
        (1 - c ^ 2) ^ (m + 1) / (2 * ((m : ℝ) + 1)) := by
    have hcongr : EqOn
        (fun r : ℝ ↦ r * (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ m)
        (fun r : ℝ ↦ r * (1 - r ^ 2) ^ m)
        (uIcc c (1 : ℝ)) := by
      intro r hr
      rw [uIcc_of_le hc1.le] at hr
      have hr2 : c ^ 2 ≤ r ^ 2 := by nlinarith [hr.1, hc0]
      have hmin : min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2) = 1 - r ^ 2 := by
        apply min_eq_left
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        nlinarith
      dsimp only
      rw [hmin]
    rw [intervalIntegral.integral_congr hcongr]
    let F2 : ℝ → ℝ := fun r ↦ -((2 * ((m : ℝ) + 1))⁻¹ * (1 - r ^ 2) ^ (m + 1))
    have hderiv2 : ∀ r ∈ uIcc c (1 : ℝ), HasDerivAt F2 (r * (1 - r ^ 2) ^ m) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ m * (-2 * r)) r :=
        h1.pow (m + 1)
      have h3 : HasDerivAt F2
          (-((2 * ((m : ℝ) + 1))⁻¹ * (((m + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ m * (-2 * r)))) r :=
        (HasDerivAt.const_mul (2 * ((m : ℝ) + 1))⁻¹ h2).neg
      convert h3 using 1
      push_cast
      field_simp [hm1_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2
      ((continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow m)).intervalIntegrable c
        1)]
    dsimp only [F2]
    simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, neg_zero, zero_sub]
    field_simp [hm1_ne]
  rw [hpart1, hpart2, pow_succ]
  field_simp [hm1_ne]
  ring

/-- Polar-coordinate lower-Lebesgue integral on `ℂ` for radial functions supported on the open
unit disk. -/
private lemma lintegral_complex_radial_ball {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ g r) :
    (∫⁻ z : ℂ, ENNReal.ofReal (if ‖z‖ < 1 then g ‖z‖ else 0)) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (∫ r in Ioc (0 : ℝ) 1, r * g r) := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hnorm_polar : ∀ p : ℝ × ℝ, p ∈ Complex.polarCoord.target →
      ‖Complex.polarCoord.symm p‖ = p.1 := by
    intro p hp
    rw [Complex.polarCoord_target] at hp
    have hunit : ‖(p.2.cos : ℂ) + (p.2.sin : ℂ) * Complex.I‖ = 1 := by
      have hsq : ‖(p.2.cos : ℂ) + (p.2.sin : ℂ) * Complex.I‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hcs : p.2.cos ^ 2 + p.2.sin ^ 2 = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq p.2
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, zero_add, add_zero, zero_pow two_ne_zero, ← sq]
        linarith
      nlinarith [norm_nonneg ((p.2.cos : ℂ) + (p.2.sin : ℂ) * Complex.I)]
    rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hp.1.le, hunit, mul_one]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1}
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (S.indicator (fun q ↦ q.1 * g (Set.projIcc 0 1 zero_le_one q.1)) p)
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp
      ((continuous_fst.mul
        (hg_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
          continuous_fst))
          fun p ↦ (Set.projIcc 0 1 zero_le_one p.1).2)).measurable.indicator hS_open.measurableSet)
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • ENNReal.ofReal (if ‖Complex.polarCoord.symm p‖ < 1 then
          g ‖Complex.polarCoord.symm p‖ else 0))
      F Complex.polarCoord.target := by
    intro p hp
    have hr0 : 0 < p.1 := by rw [Complex.polarCoord_target] at hp; exact hp.1
    dsimp only [F]
    rw [hnorm_polar p hp, smul_eq_mul, ← ENNReal.ofReal_mul hr0.le]
    by_cases hr1 : p.1 < 1
    · have hpS : p ∈ S := ⟨hr0, hr1⟩
      simp only [hr1, ↓reduceIte, Set.indicator_of_mem hpS,
        Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩]
    · have hpS : p ∉ S := fun h ↦ hr1 h.2
      simp only [hr1, ↓reduceIte, mul_zero, Set.indicator_of_notMem hpS]
  have htarget_meas : MeasurableSet Complex.polarCoord.target :=
    measurableSet_Ioi.prod measurableSet_Ioo
  change (∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal (if ‖Complex.polarCoord.symm p‖ < 1 then
        g ‖Complex.polarCoord.symm p‖ else 0)) = _
  rw [setLIntegral_congr_fun htarget_meas hcongr,
    Complex.polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod _ hF_meas.aemeasurable]
  have hFy : ∀ x y : ℝ, F (x, y) = F (x, 0) := fun _ _ ↦ rfl
  simp_rw [hFy]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  have hF0_meas : Measurable (fun x : ℝ ↦ F (x, 0)) :=
    hF_meas.comp (measurable_id.prodMk measurable_const)
  rw [hpi, lintegral_mul_const _ hF0_meas, mul_comm]
  congr 1
  have hdisj_Ioc_Ioi : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi hdisj_Ioc_Ioi]
  have hIoi1 : (∫⁻ r in Ioi (1 : ℝ), F (r, 0)) = 0 := by
    have h0 : EqOn (fun r : ℝ ↦ F (r, 0)) (fun _ ↦ 0) (Ioi (1 : ℝ)) := by
      intro r hr
      have hnot : (r, (0 : ℝ)) ∉ S := fun h ↦ not_lt.mpr (le_of_lt hr) h.2
      dsimp only [F]
      simp [Set.indicator_of_notMem hnot]
    rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
  rw [hIoi1, add_zero]
  have hae : (fun r : ℝ ↦ F (r, 0)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun r ↦ ENNReal.ofReal (r * g r) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))),
      ae_restrict_mem measurableSet_Ioc] with r hr hmem
    have hr0 : 0 < r := hmem.1
    have hr1 : r < 1 := lt_of_le_of_ne hmem.2 hr
    have hpS : (r, (0 : ℝ)) ∈ S := ⟨hr0, hr1⟩
    dsimp only [F]
    simp [Set.indicator_of_mem hpS, Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal]
  · exact (continuousOn_id.mul hg_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    exact mul_nonneg hr.1.le (hg_nonneg r ⟨hr.1.le, hr.2⟩)

/-- Exact volume ratio of the projective cone `projCone c e₀` in `ℂ^d` (`2 ≤ d`, `0 < c < 1`):
`volume (projCone c e₀) = ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)) * volume (Metric.ball 0 1)`. -/
private lemma volume_projCone_eq {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    volume (projCone c e₀) =
      ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
  intro e₀
  let splitEquiv : EuclideanSpace ℂ (Fin d) ≃ₗ[ℝ]
      ℂ × EuclideanSpace ℂ (Fin (d - 1)) :=
    { toFun := fun x ↦ (x ⟨0, by omega⟩, WithLp.toLp 2 fun j : Fin (d - 1) ↦ x ⟨j.1 + 1, by omega⟩)
      invFun := fun p ↦
        WithLp.toLp 2 fun i : Fin d ↦
          if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi0]; simp
        · simp [hi, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      right_inv := fun ⟨z, y⟩ ↦ by
        ext j
        · simp
        · simp
      map_add' := fun x y ↦ by ext j <;> simp
      map_smul' := fun r x ↦ by ext j <;> simp }
  let Φ : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ]
      WithLp 2 (ℂ × EuclideanSpace ℂ (Fin (d - 1))) :=
    { toLinearEquiv := splitEquiv.trans
        (WithLp.linearEquiv 2 ℝ (ℂ × EuclideanSpace ℂ (Fin (d - 1)))).symm
      norm_map' := fun x ↦ by
        have hsq : ‖WithLp.toLp 2 (splitEquiv x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hd_eq : (d - 1) + 1 = d := by omega
          have hfin : ∑ i : Fin d, ‖x i‖ ^ 2 =
              ‖x ⟨0, by omega⟩‖ ^ 2 + ∑ j : Fin (d - 1), ‖x ⟨j.1 + 1, by omega⟩‖ ^ 2 := by
            rw [← Equiv.sum_comp (finCongr hd_eq) (fun i : Fin d ↦ ‖x i‖ ^ 2),
              Fin.sum_univ_succ]
            rfl
          exact hfin.symm
        change ‖WithLp.toLp 2 (splitEquiv x)‖ = ‖x‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (splitEquiv x)), norm_nonneg x] }
  let Ψ : EuclideanSpace ℂ (Fin d) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin (d - 1)) :=
    Φ.toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin (d - 1)))).symm
  have hΨ_mp : MeasurePreserving Ψ :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (U := ℂ) (V := EuclideanSpace ℂ (Fin (d - 1)))).comp Φ.measurePreserving
  have hΨ_apply : ∀ x : EuclideanSpace ℂ (Fin d),
      Ψ x = (x ⟨0, by omega⟩, WithLp.toLp 2 fun j : Fin (d - 1) ↦ x ⟨j.1 + 1, by omega⟩) :=
    fun _ ↦ rfl
  have hΨ_norm_sq : ∀ x : EuclideanSpace ℂ (Fin d),
      ‖x‖ ^ 2 = ‖(Ψ x).1‖ ^ 2 + ‖(Ψ x).2‖ ^ 2 := by
    intro x
    have h1 := Φ.norm_map x
    have h2 : ‖Φ x‖ ^ 2 = ‖x‖ ^ 2 := by rw [h1]
    rw [WithLp.prod_norm_sq_eq_of_L2] at h2
    exact h2.symm
  have hΨ_inner : ∀ x : EuclideanSpace ℂ (Fin d), ‖⟪x, e₀⟫_ℂ‖ = ‖(Ψ x).1‖ := by
    intro x
    have h1 : ⟪x, e₀⟫_ℂ = star (x ⟨0, by omega⟩) := by
      dsimp only [e₀]
      rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h1, norm_star, hΨ_apply]
  let B_prod : Set (ℂ × EuclideanSpace ℂ (Fin (d - 1))) :=
    { p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 }
  let K_prod : Set (ℂ × EuclideanSpace ℂ (Fin (d - 1))) :=
    { p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ c ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < ‖p.1‖ ^ 2 }
  have hB_pre : Ψ ⁻¹' B_prod = Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    ext x
    simp only [Set.mem_preimage, B_prod, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    rw [← hΨ_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; nlinarith [norm_nonneg x]
  have hK_pre : Ψ ⁻¹' K_prod = projCone c e₀ := by
    ext x
    simp only [Set.mem_preimage, K_prod, projCone, Set.mem_ofPred_eq]
    rw [← hΨ_norm_sq, ← hΨ_inner]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith [norm_nonneg x], ?_⟩
      have hsq : (c * ‖x‖) ^ 2 < ‖⟪x, e₀⟫_ℂ‖ ^ 2 := by nlinarith
      nlinarith [mul_nonneg hc0.le (norm_nonneg x), norm_nonneg ⟪x, e₀⟫_ℂ]
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith [norm_nonneg x], ?_⟩
      have hsq : (c * ‖x‖) ^ 2 < ‖⟪x, e₀⟫_ℂ‖ ^ 2 :=
        pow_lt_pow_left₀ h2 (mul_nonneg hc0.le (norm_nonneg x)) two_ne_zero
      nlinarith
  have hB_meas : MeasurableSet B_prod :=
    isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
      |>.measurableSet
  have hK_meas : MeasurableSet K_prod :=
    (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
      |>.inter (isOpen_lt (continuous_const.mul ((continuous_fst.norm.pow 2).add
        (continuous_snd.norm.pow 2))) (continuous_fst.norm.pow 2))).measurableSet
  have hvol_B : volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) = volume B_prod := by
    rw [← hB_pre, hΨ_mp.measure_preimage hB_meas.nullMeasurableSet]
  have hvol_K : volume (projCone c e₀) = volume K_prod := by
    rw [← hK_pre, hΨ_mp.measure_preimage hK_meas.nullMeasurableSet]
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  let ω : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (d - 1))) 1)
  have hfrC : Module.finrank ℝ ℂ = 2 := by
    have h2 := gerzonBound_complex 2
    rw [gerzonBound_def] at h2
    split_ifs at h2 with h
    · exact h
    · omega
  have hfr_tail : Module.finrank ℝ (EuclideanSpace ℂ (Fin (d - 1))) = 2 * (d - 1) := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℂ)).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfrC,
      smul_eq_mul, Nat.mul_comm]
  have hB_fubini :
      volume B_prod =
        ω * ∫⁻ z : ℂ, ENNReal.ofReal (if ‖z‖ < 1 then (1 - ‖z‖ ^ 2) ^ (d - 1) else 0) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hB_meas, ← lintegral_const_mul']
    · refine lintegral_congr fun z ↦ ?_
      by_cases hz : ‖z‖ < 1
      · have hslice : Prod.mk z ⁻¹' B_prod =
            Metric.ball (0 : EuclideanSpace ℂ (Fin (d - 1))) (Real.sqrt (1 - ‖z‖ ^ 2)) := by
          ext y
          simp only [Set.mem_preimage, B_prod, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
          have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          rw [Real.lt_sqrt (norm_nonneg y)]
          constructor <;> intro h <;> linarith
        simp only [hz, ↓reduceIte]
        rw [hslice, Measure.addHaar_ball _ _ (Real.sqrt_nonneg _), hfr_tail,
          pow_mul, Real.sq_sqrt (by nlinarith [norm_nonneg z]), mul_comm]
      · have hslice : Prod.mk z ⁻¹' B_prod = ∅ := by
          ext y
          simp only [Set.mem_preimage, B_prod, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          nlinarith [norm_nonneg z, norm_nonneg y]
        simp only [hz, ↓reduceIte]
        rw [hslice, measure_empty, ENNReal.ofReal_zero, mul_zero]
    · exact measure_ball_lt_top.ne
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have hK_fubini :
      volume K_prod =
        ω * ∫⁻ z : ℂ, ENNReal.ofReal (if ‖z‖ < 1 then
          (min (1 - ‖z‖ ^ 2) (((1 - c ^ 2) / c ^ 2) * ‖z‖ ^ 2)) ^ (d - 1) else 0) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hK_meas, ← lintegral_const_mul']
    · refine lintegral_congr fun z ↦ ?_
      by_cases hz : ‖z‖ < 1
      · have hnonneg : 0 ≤ min (1 - ‖z‖ ^ 2) (((1 - c ^ 2) / c ^ 2) * ‖z‖ ^ 2) :=
          le_min (by nlinarith [norm_nonneg z])
            (mul_nonneg (div_nonneg (by nlinarith) hc2_pos.le) (sq_nonneg _))
        have hslice : Prod.mk z ⁻¹' K_prod =
            Metric.ball (0 : EuclideanSpace ℂ (Fin (d - 1)))
              (Real.sqrt (min (1 - ‖z‖ ^ 2) (((1 - c ^ 2) / c ^ 2) * ‖z‖ ^ 2))) := by
          ext y
          simp only [Set.mem_preimage, K_prod, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
          rw [Real.lt_sqrt (norm_nonneg y), lt_min_iff]
          have hiff : c ^ 2 * (‖z‖ ^ 2 + ‖y‖ ^ 2) < ‖z‖ ^ 2 ↔
              ‖y‖ ^ 2 < ((1 - c ^ 2) / c ^ 2) * ‖z‖ ^ 2 := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ hc2_pos]
            constructor <;> intro h <;> nlinarith
          rw [hiff]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
        simp only [hz, ↓reduceIte]
        rw [hslice, Measure.addHaar_ball _ _ (Real.sqrt_nonneg _), hfr_tail,
          pow_mul, Real.sq_sqrt hnonneg, mul_comm]
      · have hslice : Prod.mk z ⁻¹' K_prod = ∅ := by
          ext y
          simp only [Set.mem_preimage, K_prod, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨h1, _⟩
          nlinarith [norm_nonneg z, norm_nonneg y]
        simp only [hz, ↓reduceIte]
        rw [hslice, measure_empty, ENNReal.ofReal_zero, mul_zero]
    · exact measure_ball_lt_top.ne
  have hg1_cont : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (d - 1)) (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).pow (d - 1)).continuousOn
  have hg1_nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - r ^ 2) ^ (d - 1) := fun r hr ↦
    pow_nonneg (by nlinarith [hr.1, hr.2]) _
  have hg2_cont : ContinuousOn
      (fun r : ℝ ↦ (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ (d - 1)) (Icc 0 1) :=
    (((continuous_const.sub (continuous_pow 2)).min
      (continuous_const.mul (continuous_pow 2))).pow (d - 1)).continuousOn
  have hg2_nonneg : ∀ r ∈ Icc (0 : ℝ) 1,
      0 ≤ (min (1 - r ^ 2) (((1 - c ^ 2) / c ^ 2) * r ^ 2)) ^ (d - 1) := fun r hr ↦
    pow_nonneg (le_min (by nlinarith [hr.1, hr.2])
      (mul_nonneg (div_nonneg (by nlinarith) hc2_pos.le) (sq_nonneg _))) _
  rw [hvol_K, hvol_B, hK_fubini, hB_fubini,
    lintegral_complex_radial_ball hg2_cont hg2_nonneg,
    lintegral_complex_radial_ball hg1_cont hg1_nonneg,
    radial_cone_integral (d - 1) hc0 hc1, radial_beta_integral (d - 1)]
  have h1c2_nn : 0 ≤ (1 - c ^ 2) ^ (d - 1) := pow_nonneg (by nlinarith) _
  have hden_nn : 0 ≤ 1 / (2 * (((d - 1 : ℕ) : ℝ) + 1)) := by positivity
  rw [div_eq_mul_one_div, ENNReal.ofReal_mul h1c2_nn]
  ring

/-- **Exponential packing bound** (Theorem 2.19(iv),
`CONTINUOUS.tex:548-551`): for unit vectors `τ₁, ..., τₙ` in `𝕜^d` (`2 ≤ d`, `2 ≤ n`),
`1 - 2 * n ^ (-1 / (d - 1)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`. -/
theorem exponential_packing_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    (1 : ℝ) - 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn)
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) := by
  obtain ⟨σ, hσ_norm, hσ_inner⟩ := exists_complex_isometric_vectors τ hnorm
  have hsup_eq :
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn) (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) =
        (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn)
          (fun p ↦ ‖⟪σ p.1, σ p.2⟫_ℂ‖) := by
    refine Finset.sup'_congr (offDiagFinPairs_nonempty hn) rfl fun p _ ↦ ?_
    exact (hσ_inner p.1 p.2).symm
  rw [hsup_eq]
  set M : ℝ := (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn)
    (fun p ↦ ‖⟪σ p.1, σ p.2⟫_ℂ‖)
  have hM_nonneg : 0 ≤ M := by
    have hp0 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ offDiagFinPairs n := by
      simp [mem_offDiagFinPairs_iff, Fin.ext_iff]
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪σ p.1, σ p.2⟫_ℂ‖) hp0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrpow_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hn_pos _
  by_cases hM1 : 1 ≤ M
  · linarith
  push Not at hM1
  let c : ℝ := Real.sqrt ((1 + M) / 2)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc1 : c < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)
  have hc_sq : c ^ 2 = (1 + M) / 2 := Real.sq_sqrt (by linarith)
  have h2c2 : 2 * c ^ 2 - 1 = M := by linarith
  have h1c2 : 1 - c ^ 2 = (1 - M) / 2 := by linarith
  have hdisj : Pairwise fun j k : Fin n ↦ Disjoint (projCone c (σ j)) (projCone c (σ k)) := by
    intro j k hjk
    refine projCone_disjoint hc0 hc1 (hσ_norm j) (hσ_norm k) ?_
    rw [h2c2]
    exact Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪σ p.1, σ p.2⟫_ℂ‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hjk⟩)
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have hvol_each : ∀ j : Fin n,
      volume (projCone c (σ j)) =
        ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
    intro j
    obtain ⟨U, hUe, hUinner⟩ := exists_householder_unitary he₀ (hσ_norm j)
    have hpre : U ⁻¹' projCone c (σ j) = projCone c e₀ := by
      ext x
      simp only [Set.mem_preimage, projCone, Set.mem_ofPred_eq, U.norm_map, ← hUe, hUinner]
    rw [← volume_projCone_eq hd hc0 hc1, ← hpre,
      U.measurePreserving.measure_preimage (projCone_isOpen c (σ j)).nullMeasurableSet]
  have hunion_sub : (⋃ j ∈ (Finset.univ : Finset (Fin n)), projCone c (σ j)) ⊆
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 :=
    Set.iUnion₂_subset fun j _ ↦ projCone_subset_ball c (σ j)
  have hsum_le :
      (∑ j : Fin n, volume (projCone c (σ j))) ≤
        volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
    rw [← measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk)
      (fun j _ ↦ (projCone_isOpen c (σ j)).measurableSet)]
    exact measure_mono hunion_sub
  simp_rw [hvol_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
  have hV_pos : 0 < V := by
    dsimp only [V]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  have hV_lt_top : V < ⊤ := measure_ball_lt_top
  have hprod_le : (n : ℝ≥0∞) * ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)) ≤ 1 := by
    have h1 : V * ((n : ℝ≥0∞) * ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1))) ≤ V * 1 := by
      have hsum_V : (n : ℝ≥0∞) * (ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)) * V) ≤ V := hsum_le
      calc V * ((n : ℝ≥0∞) * ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)))
          = (n : ℝ≥0∞) * (ENNReal.ofReal ((1 - c ^ 2) ^ (d - 1)) * V) := by ring
        _ ≤ V := hsum_V
        _ = V * 1 := (mul_one V).symm
    exact (ENNReal.mul_le_mul_iff_right hV_pos.ne' hV_lt_top.ne).mp h1
  have hreal_le : (n : ℝ) * (1 - c ^ 2) ^ (d - 1) ≤ 1 := by
    have h1c2_nn : 0 ≤ (1 - c ^ 2) ^ (d - 1) := pow_nonneg (by nlinarith) _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hprod_le
    exact ENNReal.ofReal_le_one.mp hprod_le
  rw [h1c2] at hreal_le
  have h1M_pos : 0 < 1 - M := by linarith
  have h2_1M_pos : 0 < 2 / (1 - M) := by positivity
  have hn_le_pow : (n : ℝ) ≤ (2 / (1 - M)) ^ (d - 1) := by
    have hpow_pos : 0 < ((1 - M) / 2) ^ (d - 1) := pow_pos (by positivity) _
    have hinv : ((2 / (1 - M)) ^ (d - 1)) * (((1 - M) / 2) ^ (d - 1)) = 1 := by
      rw [← mul_pow]
      have : (2 / (1 - M)) * ((1 - M) / 2) = 1 := by field_simp [h1M_pos.ne']
      rw [this, one_pow]
    calc (n : ℝ) = ((n : ℝ) * ((1 - M) / 2) ^ (d - 1)) * (2 / (1 - M)) ^ (d - 1) := by
          calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
            _ = (n : ℝ) * (((2 / (1 - M)) ^ (d - 1)) * (((1 - M) / 2) ^ (d - 1))) := by rw [hinv]
            _ = _ := by ring
      _ ≤ 1 * (2 / (1 - M)) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hreal_le (pow_nonneg h2_1M_pos.le _)
      _ = (2 / (1 - M)) ^ (d - 1) := one_mul _
  let α : ℝ := 1 / ((d : ℝ) - 1)
  have hα_pos : 0 < α := div_pos zero_lt_one hd1_pos
  have hd_sub_cast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hrpow_le : (n : ℝ) ^ α ≤ 2 / (1 - M) := by
    calc (n : ℝ) ^ α ≤ ((2 / (1 - M)) ^ (d - 1)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_pow hα_pos.le
      _ = ((2 / (1 - M)) ^ (((d - 1 : ℕ) : ℝ))) ^ α := by rw [Real.rpow_natCast]
      _ = (2 / (1 - M)) ^ ((((d - 1 : ℕ) : ℝ)) * α) :=
          (Real.rpow_mul h2_1M_pos.le _ _).symm
      _ = (2 / (1 - M)) ^ (1 : ℝ) := by
          congr 1
          rw [hd_sub_cast]
          dsimp only [α]
          field_simp [hd1_pos.ne']
      _ = 2 / (1 - M) := Real.rpow_one _
  have hmul_le2 : (n : ℝ) ^ α * (1 - M) ≤ 2 := (le_div_iff₀ h1M_pos).mp hrpow_le
  have hneg_α : -α = -(1 : ℝ) / ((d : ℝ) - 1) := by dsimp only [α]; ring
  have h1M_le : 1 - M ≤ 2 * (n : ℝ) ^ (-α) := by
    have hpos_neg : 0 < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos hn_pos _
    calc 1 - M = ((n : ℝ) ^ (-α) * (n : ℝ) ^ α) * (1 - M) := by
          rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = (n : ℝ) ^ (-α) * ((n : ℝ) ^ α * (1 - M)) := by ring
      _ ≤ (n : ℝ) ^ (-α) * 2 := mul_le_mul_of_nonneg_left hmul_le2 hpos_neg.le
      _ = 2 * (n : ℝ) ^ (-α) := mul_comm _ _
  rw [← hneg_α]
  linarith

end ExponentialBound

end Papers.arxiv_2109_09296
