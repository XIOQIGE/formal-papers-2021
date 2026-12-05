module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12465.Carleman
public import Papers.arxiv_2110_12465.Observability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Formalizes under standard Lean axioms:
1. `posBoundary_literal_empty`: disproof of the literal `(1.2)` definition (`main.tex:246`)
   omitting `v ≠ 0` (`∂Ω_+(t) = ∅` unconditionally).
2. `literal_carleman_false`: disproof of the literal `(1.5)` statement (`main.tex:278`) with
   fixed coefficient `1` on `s² ∫_Q |u|² e^{2sφ}`, via an explicit counterexample on
   `Ω = ball 0 1 ⊂ ℝ²`, `T = 1`, `N = 2`, non-diagonal `H⁰`, `φ(x, t) = t / 8`, and `u ≡ e₀`.
3. `carleman_nonvacuous_witness`: joint non-vacuity witness for `carleman_estimate` with
   non-diagonal `H⁰, H¹`, nonzero `H², P`, `φ(x, t) = t`, and nonzero `u, F`.
4. `observability_nonvacuous_witness`: joint non-vacuity witness for `observability_inequality` on
   `Ω = ball 0 1 ⊂ ℝ²`, `T = 6` with non-diagonal `H⁰, H¹`, nonzero `H², P`, `η(x) = x₀`, and
   `u(x, t) = exp (-t) e₀` satisfying `Lu = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

section WitnessHelpers

private def unitBall2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1

private theorem isSmoothBoundedDomain_unitBall2 :
    TauCeti.PDE.IsSmoothBoundedDomain unitBall2 := by
  have hc :=
    TauCeti.PDE.isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hint : interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = unitBall2 :=
    TauCeti.PDE.interior_closedBall_eq_ball (n := 2) (by decide) _ zero_lt_one
  exact hint ▸ hc.isSmoothBoundedDomain_interior

private theorem volume_unitBall2_toReal_pos :
    0 < (volume unitBall2).toReal := by
  have hpos : 0 < volume unitBall2 :=
    Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hlt : volume unitBall2 < ⊤ := Metric.isBounded_ball.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private theorem isC1MatrixOnClosure_const {d N : ℕ} (S : Set (SpaceTime d))
    (A : Matrix (Fin N) (Fin N) ℝ) :
    IsC1MatrixOnClosure S (fun _ : SpaceTime d => A) := by
  rw [isC1MatrixOnClosure_def]
  intro i j
  rw [isC1OnClosure_iff]
  exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private theorem isLInfMatrixOn_const {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsLInfMatrixOn (cylOpenSet Ω T) (fun _ : SpaceTime d => A) := by
  rw [isLInfMatrixOn_def]
  intro i j
  have : IsFiniteMeasure (volume.restrict (cylOpenSet Ω T)) :=
    isFiniteMeasure_cylOpenSet hΩ.isBounded T
  exact memLp_const (A i j)

private def e0Vec2 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

private theorem e0Vec2_zero : e0Vec2 0 = 1 := by
  simp [e0Vec2]

private theorem e0Vec2_one : e0Vec2 1 = 0 := by
  simp [e0Vec2]

private theorem norm_e0Vec2 : ‖e0Vec2‖ = 1 := by
  simp [e0Vec2]

private theorem norm_sq_e0Vec2 : ‖e0Vec2‖ ^ 2 = 1 := by
  rw [norm_e0Vec2, one_pow]

private theorem quad_form_of2 (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v, v⟫_ℝ =
      a * v 0 ^ 2 + (b + c) * v 0 * v 1 + d * v 1 ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem norm_sq_vec2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem ae_restrict_of_set_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s = t) {f g : α → β} (h : f =ᵐ[μ.restrict s] g) :
    f =ᵐ[μ.restrict t] g :=
  hst ▸ h

private theorem exists_h1Cyl_e0_of_smooth
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T) {g : SpaceTime 2 → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ u : H1Cyl hΩ.isOpen T 2,
      (h1ValVec u =ᵐ[volume.restrict (cylOpenSet Ω T)] fun z => g z • e0Vec2) ∧
      (∀ k : Fin 3, h1PartialVec u k =ᵐ[volume.restrict (cylOpenSet Ω T)]
        fun z => fderiv ℝ g z (stDir k) • e0Vec2) ∧
      (∀ t ∈ Icc 0 T, h1TimeTrace hΩ T t u =ᵐ[volume.restrict Ω]
        fun x => g (mkST x t) • e0Vec2) := by
  have hg_cd : ContDiffOn ℝ 1 g (univ : Set (SpaceTime 2)) := hg.contDiffOn
  have hcpt : IsCompact (closure (cylOpenSet Ω T)) := isCompact_closure_cylOpenSet hΩ.isBounded T
  have hQsub : (cylOpen hΩ.isOpen T : Set (SpaceTime 2)) ⊆ closure (cylOpenSet Ω T) := by
    rw [coe_cylOpen]
    exact subset_closure
  obtain ⟨u₀, hu₀_val_raw, hu₀_grad_raw⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (p := (2 : ENNReal)) (Omega := cylOpen hΩ.isOpen T)
      isOpen_univ hg_cd hcpt hQsub (subset_univ _)
  let u : H1Cyl hΩ.isOpen T 2 := WithLp.toLp 2 ![u₀, 0]
  have hu0 : u 0 = u₀ := rfl
  have hu1 : u 1 = 0 := rfl
  have hQ_eq : (cylOpen hΩ.isOpen T : Set (SpaceTime 2)) = cylOpenSet Ω T :=
    coe_cylOpen hΩ.isOpen T
  have hu₀_val : (TauCeti.W1p.value u₀ : SpaceTime 2 → ℝ) =ᵐ[volume.restrict (cylOpenSet Ω T)] g :=
    ae_restrict_of_set_eq hQ_eq hu₀_val_raw
  have hu₀_grad : (TauCeti.W1p.gradient u₀ : SpaceTime 2 → SpaceTime 2) =ᵐ[
      volume.restrict (cylOpenSet Ω T)] _root_.gradient g :=
    ae_restrict_of_set_eq hQ_eq hu₀_grad_raw
  have hval_ae : h1ValVec u =ᵐ[volume.restrict (cylOpenSet Ω T)] fun z => g z • e0Vec2 := by
    have hz1 : (TauCeti.W1p.value (u 1) : SpaceTime 2 → ℝ) =ᵐ[
        volume.restrict (cylOpenSet Ω T)] fun _ => (0 : ℝ) := by
      rw [hu1]
      have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      rw [h0]
      exact ae_restrict_of_set_eq hQ_eq
        (Lp.coeFn_zero ℝ 2 (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime 2))))
    filter_upwards [hu₀_val, hz1] with z h0z h1z
    ext i
    fin_cases i
    · simp [h1ValVec_apply, hu0, h0z, e0Vec2_zero]
    · simp [h1ValVec_apply, h1z, e0Vec2_one]
  have hpar_ae : ∀ k : Fin 3, h1PartialVec u k =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => fderiv ℝ g z (stDir k) • e0Vec2 := fun k => by
    have hz1 : (TauCeti.W1p.gradient (u 1) : SpaceTime 2 → SpaceTime 2) =ᵐ[
        volume.restrict (cylOpenSet Ω T)] fun _ => (0 : SpaceTime 2) := by
      rw [hu1]
      have h0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) = 0 := by
        rw [← TauCeti.W1p.gradientL_apply, map_zero]
      rw [h0]
      exact ae_restrict_of_set_eq hQ_eq
        (Lp.coeFn_zero (SpaceTime 2) 2
          (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime 2))))
    filter_upwards [hu₀_grad, hz1] with z h0z h1z
    ext i
    fin_cases i
    · change h1PartialVec u k z 0 = (fderiv ℝ g z (stDir k) • e0Vec2) 0
      have hdiff : DifferentiableAt ℝ g z := (hg.differentiable one_ne_zero) z
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).fderiv
      rw [h1PartialVec_apply, hu0, h0z, PiLp.smul_apply, smul_eq_mul, e0Vec2_zero, mul_one,
        ← InnerProductSpace.toDual_apply_apply, ← hfd]
    · simp [h1PartialVec_apply, h1z, e0Vec2_one]
  have hg_c1 : IsC1OnClosure (cylOpenSet Ω T) g := by
    rw [isC1OnClosure_iff]
    exact ⟨univ, isOpen_univ, subset_univ _, hg_cd⟩
  have htime_ae : ∀ t ∈ Icc 0 T, h1TimeTrace hΩ T t u =ᵐ[volume.restrict Ω]
      fun x => g (mkST x t) • e0Vec2 := fun t ht => by
    have ht0 : (timeTraceL hΩ T t (u 0) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
        fun x => g (mkST x t) := by
      rw [hu0]
      exact timeTrace_eq_of_isC1OnClosure hΩ hT ht hg_c1 hu₀_val
    have ht1 : (timeTraceL hΩ T t (u 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω]
        fun _ => (0 : ℝ) := by
      rw [hu1, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
    filter_upwards [ht0, ht1] with x h0x h1x
    ext i
    fin_cases i
    · simp [h1TimeTrace_apply, h0x, e0Vec2_zero]
    · simp [h1TimeTrace_apply, h1x, e0Vec2_one]
  exact ⟨u, hval_ae, hpar_ae, htime_ae⟩

private theorem cylOpenSet_exp_time_integral {a : ℝ} (ha : a ≠ 0) :
    ∫ z in cylOpenSet unitBall2 1, Real.exp (a * z.snd) =
      (volume unitBall2).toReal * ((Real.exp a - 1) / a) := by
  let f : SpaceTime 2 → ℝ := fun z => Real.exp (a * z.snd)
  have hf_cont : Continuous f := by
    have hproj : Continuous fun z : SpaceTime 2 => z.snd :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).continuous
    exact Real.continuous_exp.comp (continuous_const.mul hproj)
  have hf_int : IntegrableOn f (cylOpenSet unitBall2 1) volume :=
    (hf_cont.continuousOn.integrableOn_compact
      (isCompact_closure_cylOpenSet isSmoothBoundedDomain_unitBall2.isBounded 1)).mono_set
      subset_closure
  rw [setIntegral_cylOpenSet_fubini_space_time hf_int]
  have hinner : ∫ t in Ioo (0 : ℝ) 1, f (mkST 0 t) = (Real.exp a - 1) / a := by
    simp only [f, mkST_snd]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun t => Real.exp (a * t) / a
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (a * t)) t := fun t _ => by
      have hlin : HasDerivAt (fun r : ℝ => a * r) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hexp := (hlin.exp).div_const a
      refine hexp.congr_deriv ?_
      field_simp [ha]
    have hint : IntervalIntegrable (fun t => Real.exp (a * t)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    simp only [mul_one, mul_zero, Real.exp_zero, sub_div]
  have hconst_fn : (fun x : EuclideanSpace ℝ (Fin 2) => ∫ t in Ioo (0 : ℝ) 1, f (mkST x t)) =
      fun _ => (Real.exp a - 1) / a := by
    funext x
    simpa [f, mkST_snd] using hinner
  rw [hconst_fn, setIntegral_const, smul_eq_mul, measureReal_def]

end WitnessHelpers

section DisproofsAndWitnesses

/-- Disproof of the literal `(1.2)` definition (`main.tex:246`) omitting `v ≠ 0`: taking `v = 0`
yields `0 < 0`, so the literal set is empty for all `d, N, Ω, H, t`. -/
theorem posBoundary_literal_empty {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    {x ∈ frontier Ω |
      ∀ v : EuclideanSpace ℝ (Fin N), 0 < ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ} =
      ∅ := by
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_forall]
  intro _
  refine ⟨0, ?_⟩
  simp

/-- Disproof of literal `(1.5)` (`main.tex:278`, coefficient `1` on `s² ∫_Q |u|² e^{2sφ}`):
on `Ω = ball 0 1 ⊂ ℝ²`, `T = 1`, `N = 2`, `H⁰ = !![1, 1/2; 1/2, 1]`, `H¹ = H² = 0`, `P = 0`,
`φ(x, t) = t / 8`, and constant `u ≡ e₀`, all hypotheses of Theorem 1 hold (`δ = 1 / 16`),
yet literal `(1.5)` fails for every `C > 0` and `s₀ > 0` at `s = s₀`. -/
theorem literal_carleman_false :
    ¬ (∀ {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (_hT : 0 < T)
      {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
      (_hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
      (_hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
      {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
      (_hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
      {φ : SpaceTime d → ℝ} (_hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
      {δ : ℝ} (_hCond : CarlemanWeightCond Ω T H φ δ),
      ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧
        ∀ s : ℝ, s₀ ≤ s →
          ∀ u : H1Cyl hΩ.isOpen T N,
          ∀ F : SpaceTime d → EuclideanSpace ℝ (Fin N),
            MemLp F 2 (volume.restrict (cylOpenSet Ω T)) →
            SatisfiesSystem hΩ.isOpen T H P F u →
            s * (∫ x in Ω,
                ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
                  h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) +
              s ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
              s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
                p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
                |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                  h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1))
                  ∂latMeasure Ω T ≤
            C * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
              C * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
                p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
                ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1))
                  ∂latMeasure Ω T +
              s * (∫ x in Ω,
                ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
                  h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T)))) := by
  intro hlit
  let H0mat : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 / 2; 1 / 2, 1]
  let H : Fin 3 → SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    Fin.cases (fun _ => H0mat) (fun _ => fun _ => 0)
  let P : SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
  let φ : SpaceTime 2 → ℝ := fun z => z.snd / 8
  have hΩ := isSmoothBoundedDomain_unitBall2
  have hT : (0 : ℝ) < 1 := one_pos
  have hH : ∀ k : Fin 3, IsC1MatrixOnClosure (cylOpenSet unitBall2 1) (H k) := by
    intro k
    induction k using Fin.cases with
    | zero => exact isC1MatrixOnClosure_const _ _
    | succ j => exact isC1MatrixOnClosure_const _ _
  have hSymm : ∀ k : Fin 3, ∀ z ∈ closure (cylOpenSet unitBall2 1), (H k z).IsSymm := by
    intro k _ _
    induction k using Fin.cases with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, H0mat]
    | succ j => simp [H]
  have hP : IsLInfMatrixOn (cylOpenSet unitBall2 1) P := isLInfMatrixOn_const hΩ 1 0
  let hφ_proj : SpaceTime 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toContinuousLinearMap
  have hφ_eq : φ = fun z => (1 / 8 : ℝ) * hφ_proj z := by
    funext z
    dsimp only [φ, hφ_proj]
    change z.snd / 8 = (1 / 8 : ℝ) * z.snd
    ring
  have hφ_cd : ContDiff ℝ 1 φ := by
    rw [hφ_eq]
    exact contDiff_const.mul hφ_proj.contDiff
  have hφ : IsC1OnClosure (cylOpenSet unitBall2 1) φ := by
    rw [isC1OnClosure_iff]
    exact ⟨univ, isOpen_univ, subset_univ _, hφ_cd.contDiffOn⟩
  have hφ_deriv : ∀ z : SpaceTime 2,
      stDeriv 0 φ z = 1 / 8 ∧ ∀ k : Fin 2, stDeriv k.succ φ z = 0 := fun z => by
    have hfd : fderiv ℝ φ z = (1 / 8 : ℝ) • hφ_proj := by
      rw [hφ_eq]
      exact (hφ_proj.hasFDerivAt.const_mul (1 / 8 : ℝ)).fderiv
    refine ⟨?_, fun k => ?_⟩
    · rw [stDeriv_def, hfd]
      simp [hφ_proj, stDir_zero]
    · rw [stDeriv_def, hfd]
      simp [hφ_proj, stDir_succ]
  have hCond : CarlemanWeightCond unitBall2 1 H φ (1 / 16 : ℝ) := by
    rw [carlemanWeightCond_def]
    refine ⟨by norm_num, fun z _ v => ?_⟩
    have hcm : carlemanMatrix H φ z = (1 / 8 : ℝ) • H0mat := by
      rw [carlemanMatrix_def, Fin.sum_univ_succ, (hφ_deriv z).1]
      have htail : ∑ j : Fin 2, stDeriv j.succ φ z • H j.succ z = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [(hφ_deriv z).2 j, zero_smul]
      rw [htail, add_zero]
      rfl
    rw [hcm, smul_toEuclideanLin, real_inner_smul_left]
    dsimp only [H0mat]
    rw [quad_form_of2, norm_sq_vec2]
    nlinarith [sq_nonneg (v 0 + v 1)]
  obtain ⟨C, s₀, _, hs₀_pos, hineq⟩ := hlit hΩ hT hH hSymm hP hφ hCond
  have hg_cd : ContDiff ℝ 1 (fun _ : SpaceTime 2 => (1 : ℝ)) := contDiff_const
  obtain ⟨u, hu_val, hu_par, hu_time⟩ := exists_h1Cyl_e0_of_smooth hΩ hT hg_cd
  have hsys : SatisfiesSystem hΩ.isOpen 1 H P 0 u := by
    rw [satisfiesSystem_iff]
    have hall : ∀ᵐ z ∂volume.restrict (cylOpenSet unitBall2 1),
        ∀ k : Fin 3, h1PartialVec u k z = 0 := by
      rw [eventually_all]
      intro k
      filter_upwards [hu_par k] with z hz
      rw [hz]
      simp
    filter_upwards [hall] with z hz
    simp only [hyperbolicOp_def, P, zero_toEuclideanLin, add_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hz k, map_zero]
  have hgoal := hineq s₀ le_rfl u 0 MemLp.zero hsys
  have hH0_e0 : ⟪H0mat.toEuclideanLin e0Vec2, e0Vec2⟫_ℝ = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
      Fin.sum_univ_two, H0mat, e0Vec2_zero, e0Vec2_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hT0 : ∫ x in unitBall2,
      ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ 1 0 u x),
        h1TimeTrace hΩ 1 0 u x⟫_ℝ * Real.exp (2 * s₀ * φ (mkST x 0)) =
      (volume unitBall2).toReal := by
    have hae : (fun x =>
        ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ 1 0 u x),
          h1TimeTrace hΩ 1 0 u x⟫_ℝ * Real.exp (2 * s₀ * φ (mkST x 0))) =ᵐ[
        volume.restrict unitBall2] fun _ => (1 : ℝ) := by
      filter_upwards [hu_time 0 ⟨le_rfl, hT.le⟩] with x hx
      have hφ0 : φ (mkST x 0) = 0 := by simp [φ]
      rw [hx, one_smul, hφ0, mul_zero, Real.exp_zero, mul_one]
      exact hH0_e0
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hT1 : ∫ x in unitBall2,
      ⟪(H 0 (mkST x 1)).toEuclideanLin (h1TimeTrace hΩ 1 1 u x),
        h1TimeTrace hΩ 1 1 u x⟫_ℝ * Real.exp (2 * s₀ * φ (mkST x 1)) =
      (volume unitBall2).toReal * Real.exp (s₀ / 4) := by
    have hae : (fun x =>
        ⟪(H 0 (mkST x 1)).toEuclideanLin (h1TimeTrace hΩ 1 1 u x),
          h1TimeTrace hΩ 1 1 u x⟫_ℝ * Real.exp (2 * s₀ * φ (mkST x 1))) =ᵐ[
        volume.restrict unitBall2] fun _ => Real.exp (s₀ / 4) := by
      filter_upwards [hu_time 1 ⟨hT.le, le_rfl⟩] with x hx
      have hφ1 : 2 * s₀ * φ (mkST x 1) = s₀ / 4 := by dsimp only [φ]; simp; ring
      rw [hx, one_smul, hφ1]
      change ⟪H0mat.toEuclideanLin e0Vec2, e0Vec2⟫_ℝ * Real.exp (s₀ / 4) = Real.exp (s₀ / 4)
      rw [hH0_e0, one_mul]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, measureReal_def]
  have hQ : ∫ z in cylOpenSet unitBall2 1,
      ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s₀ * φ z) =
      (volume unitBall2).toReal * ((Real.exp (s₀ / 4) - 1) / (s₀ / 4)) := by
    have hae : (fun z => ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s₀ * φ z)) =ᵐ[
        volume.restrict (cylOpenSet unitBall2 1)] fun z => Real.exp ((s₀ / 4) * z.snd) := by
      filter_upwards [hu_val] with z hz
      have hφz : 2 * s₀ * φ z = (s₀ / 4) * z.snd := by dsimp only [φ]; ring
      rw [hz, one_smul, norm_sq_e0Vec2, one_mul, hφz]
    rw [integral_congr_ae hae]
    exact cylOpenSet_exp_time_integral (by positivity : s₀ / 4 ≠ 0)
  have hbdry_0 : ∀ x t, bdryMatrix unitBall2 H x t = 0 := fun x t => by
    simp [bdryMatrix_def, H]
  have hneg_nn : 0 ≤ s₀ * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.1 ∈ Ioo 0 1 ∧ p.2 ∈ nonposBoundary unitBall2 H p.1},
      |⟪(bdryMatrix unitBall2 H p.2 p.1).toEuclideanLin (h1LatTrace hΩ 1 u p),
        h1LatTrace hΩ 1 u p⟫_ℝ| * Real.exp (2 * s₀ * φ (mkST p.2 p.1)) ∂latMeasure unitBall2 1 :=
    mul_nonneg hs₀_pos.le (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hpos_empty : {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.1 ∈ Ioo 0 1 ∧ p.2 ∈ frontier unitBall2 \ nonposBoundary unitBall2 H p.1} = ∅ := by
    ext ⟨t, x⟩
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, Set.mem_sdiff,
      mem_nonposBoundary_iff]
    rintro ⟨_, hx_fr, hnot⟩
    apply hnot
    refine ⟨hx_fr, fun v => ?_⟩
    rw [hbdry_0, zero_toEuclideanLin, inner_zero_left]
  have hF0 : C * (∫ z in cylOpenSet unitBall2 1,
      ‖(0 : SpaceTime 2 → EuclideanSpace ℝ (Fin 2)) z‖ ^ 2 * Real.exp (2 * s₀ * φ z)) = 0 := by
    simp
  have hlat_0 : C * s₀ * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.1 ∈ Ioo 0 1 ∧ p.2 ∈ frontier unitBall2 \ nonposBoundary unitBall2 H p.1},
      ‖h1LatTrace hΩ 1 u p‖ ^ 2 * Real.exp (2 * s₀ * φ (mkST p.2 p.1))
        ∂latMeasure unitBall2 1 = 0 := by
    rw [hpos_empty, setIntegral_empty, mul_zero]
  rw [hT0, hT1, hQ, hF0, hlat_0] at hgoal
  have hV := volume_unitBall2_toReal_pos
  have hexp_gt : 1 < Real.exp (s₀ / 4) := Real.one_lt_exp_iff.mpr (by positivity)
  have hsQ_eq : s₀ ^ 2 * ((volume unitBall2).toReal * ((Real.exp (s₀ / 4) - 1) / (s₀ / 4))) =
      s₀ * (volume unitBall2).toReal * (4 * (Real.exp (s₀ / 4) - 1)) := by
    field_simp [hs₀_pos.ne']
  rw [hsQ_eq] at hgoal
  have hsV : 0 < s₀ * (volume unitBall2).toReal := mul_pos hs₀_pos hV
  have hle : s₀ * (volume unitBall2).toReal * (1 + 4 * (Real.exp (s₀ / 4) - 1)) ≤
      s₀ * (volume unitBall2).toReal * Real.exp (s₀ / 4) := by
    linarith only [hgoal, hneg_nn]
  have hle' := le_of_mul_le_mul_left hle hsV
  linarith only [hle', hexp_gt]

/-- Joint non-vacuity witness for `carleman_estimate` (Theorem 1): on `Ω = ball 0 1 ⊂ ℝ²` and
`T = 1`, all hypotheses hold simultaneously for non-diagonal `H⁰, H¹`, nonzero `H²`, nonzero
`P = 2 • H⁰`, weight `φ(x, t) = t`, and nonzero smooth `u(x, t) = exp (-t) e₀`,
`F(x, t) = exp (-t) H⁰ e₀`, with strictly positive weighted `L²(Q)` terms. -/
theorem carleman_nonvacuous_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
      (T : ℝ) (_hT : 0 < T)
      (H : Fin 3 → SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (_hH : ∀ k : Fin 3, IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
      (_hSymm : ∀ k : Fin 3, ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
      (P : SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (_hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
      (φ : SpaceTime 2 → ℝ) (_hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
      (δ : ℝ) (_hCond : CarlemanWeightCond Ω T H φ δ)
      (u : H1Cyl hΩ.isOpen T 2) (F : SpaceTime 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ z, H 0 z 0 1 ≠ 0) ∧ (∀ z, H 1 z 0 1 ≠ 0) ∧ (∀ z, H 2 z ≠ 0) ∧ (∀ z, P z ≠ 0) ∧
      MemLp F 2 (volume.restrict (cylOpenSet Ω T)) ∧
      SatisfiesSystem hΩ.isOpen T H P F u ∧
      ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧
        0 < ∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s₀ * φ z) ∧
        0 < ∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s₀ * φ z) := by
  let H0mat : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1 / 2; 1 / 2, 2]
  let H1mat : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  let H2mat : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  let H : Fin 3 → SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k _ => ![H0mat, H1mat, H2mat] k
  let P : SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (2 : ℝ) • H0mat
  let φ : SpaceTime 2 → ℝ := fun z => z.snd
  have hΩ := isSmoothBoundedDomain_unitBall2
  have hT : (0 : ℝ) < 1 := one_pos
  have hH : ∀ k : Fin 3, IsC1MatrixOnClosure (cylOpenSet unitBall2 1) (H k) := fun k =>
    isC1MatrixOnClosure_const _ _
  have hSymm : ∀ k : Fin 3, ∀ z ∈ closure (cylOpenSet unitBall2 1), (H k z).IsSymm := by
    intro k _ _
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H, H0mat, H1mat, H2mat]
  have hP : IsLInfMatrixOn (cylOpenSet unitBall2 1) P :=
    isLInfMatrixOn_const hΩ 1 ((2 : ℝ) • H0mat)
  let hφ_proj : SpaceTime 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toContinuousLinearMap
  have hφ_eq : φ = hφ_proj := by funext z; rfl
  have hφ : IsC1OnClosure (cylOpenSet unitBall2 1) φ := by
    rw [isC1OnClosure_iff]
    exact ⟨univ, isOpen_univ, subset_univ _, hφ_eq ▸ hφ_proj.contDiff.contDiffOn⟩
  have hφ_deriv : ∀ z : SpaceTime 2,
      stDeriv 0 φ z = 1 ∧ ∀ k : Fin 2, stDeriv k.succ φ z = 0 := fun z => by
    have hfd : fderiv ℝ φ z = hφ_proj := by rw [hφ_eq]; exact hφ_proj.fderiv
    refine ⟨?_, fun k => ?_⟩
    · rw [stDeriv_def, hfd]; simp [hφ_proj, stDir_zero]
    · rw [stDeriv_def, hfd]; simp [hφ_proj, stDir_succ]
  have hCond : CarlemanWeightCond unitBall2 1 H φ (3 / 2 : ℝ) := by
    rw [carlemanWeightCond_def]
    refine ⟨by norm_num, fun z _ v => ?_⟩
    have hcm : carlemanMatrix H φ z = H0mat := by
      rw [carlemanMatrix_def, Fin.sum_univ_succ, (hφ_deriv z).1, one_smul]
      have htail : ∑ j : Fin 2, stDeriv j.succ φ z • H j.succ z = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [(hφ_deriv z).2 j, zero_smul]
      rw [htail, add_zero]
      rfl
    rw [hcm]
    dsimp only [H0mat]
    rw [quad_form_of2, norm_sq_vec2]
    nlinarith [sq_nonneg (v 0 + v 1)]
  let g : SpaceTime 2 → ℝ := fun z => Real.exp (-z.snd)
  have hg_eq : g = fun z => Real.exp (-hφ_proj z) := by funext z; rfl
  have hg_cd : ContDiff ℝ 1 g := by
    rw [hg_eq]
    exact hφ_proj.contDiff.neg.exp
  have hg_deriv : ∀ z : SpaceTime 2,
      fderiv ℝ g z (stDir 0) = -g z ∧ ∀ k : Fin 2, fderiv ℝ g z (stDir k.succ) = 0 := fun z => by
    have hlin : HasFDerivAt (fun w : SpaceTime 2 => -hφ_proj w) (-hφ_proj) z :=
      hφ_proj.hasFDerivAt.neg
    have hfd : fderiv ℝ g z = (Real.exp (-hφ_proj z)) • (-hφ_proj) := by
      rw [hg_eq]
      exact hlin.exp.fderiv
    refine ⟨?_, fun k => ?_⟩
    · rw [hfd]; simp [hφ_proj, stDir_zero, g]
    · rw [hfd]; simp [hφ_proj, stDir_succ]
  obtain ⟨u, hu_val, hu_par, _⟩ := exists_h1Cyl_e0_of_smooth hΩ hT hg_cd
  let F : SpaceTime 2 → EuclideanSpace ℝ (Fin 2) := fun z => g z • H0mat.toEuclideanLin e0Vec2
  have hF_mem : MemLp F 2 (volume.restrict (cylOpenSet unitBall2 1)) := by
    have : IsFiniteMeasure (volume.restrict (cylOpenSet unitBall2 1)) :=
      isFiniteMeasure_cylOpenSet hΩ.isBounded 1
    have hcont : Continuous F := by
      have hg_cont : Continuous g := Real.continuous_exp.comp hφ_proj.continuous.neg
      exact hg_cont.smul continuous_const
    have hbdd : ∀ z ∈ closure (cylOpenSet unitBall2 1),
        ‖F z‖ ≤ Real.exp 0 * ‖H0mat.toEuclideanLin e0Vec2‖ := by
      intro z hz
      have hzt : z.snd ∈ Icc 0 1 := (closure_cylOpenSet_subset unitBall2 1 hz).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hzt.1]))
        (norm_nonneg _)
    exact MemLp.of_bound hcont.aestronglyMeasurable
      (Real.exp 0 * ‖H0mat.toEuclideanLin e0Vec2‖)
      (by
        filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen 1).measurableSet] with z hz
        exact hbdd z (subset_closure hz))
  have hsys : SatisfiesSystem hΩ.isOpen 1 H P F u := by
    rw [satisfiesSystem_iff]
    filter_upwards [hu_val, hu_par 0, hu_par 1, hu_par 2] with z hzv hz0 hz1 hz2
    rw [hyperbolicOp_def, Fin.sum_univ_succ, Fin.sum_univ_two,
      show (Fin.succ 0 : Fin 3) = 1 from rfl, show (Fin.succ 1 : Fin 3) = 2 from rfl]
    have h0_eq : (H 0 z).toEuclideanLin (h1PartialVec u 0 z) =
        (-g z) • H0mat.toEuclideanLin e0Vec2 := by
      rw [hz0, (hg_deriv z).1, map_smul]; rfl
    have h1_eq : (H 1 z).toEuclideanLin (h1PartialVec u 1 z) = 0 := by
      rw [hz1, show (1 : Fin 3) = Fin.succ 0 from rfl, (hg_deriv z).2 0, zero_smul, map_zero]
    have h2_eq : (H 2 z).toEuclideanLin (h1PartialVec u 2 z) = 0 := by
      rw [hz2, show (2 : Fin 3) = Fin.succ 1 from rfl, (hg_deriv z).2 1, zero_smul, map_zero]
    have hP_eq : (P z).toEuclideanLin (h1ValVec u z) =
        (2 * g z) • H0mat.toEuclideanLin e0Vec2 := by
      rw [hzv, map_smul]
      change (g z) • (((2 : ℝ) • H0mat).toEuclideanLin e0Vec2) = _
      rw [smul_toEuclideanLin, smul_smul, mul_comm]
    rw [h0_eq, h1_eq, h2_eq, hP_eq]
    simp only [add_zero, F, ← add_smul]
    congr 1
    ring
  obtain ⟨c, C, s₀, hc, hC, hs₀, _⟩ := carleman_estimate hΩ hT hH hSymm hP hφ hCond
  have hH0_nd : ∀ z, H 0 z 0 1 ≠ 0 := fun _ => by norm_num [H, H0mat]
  have hH1_nd : ∀ z, H 1 z 0 1 ≠ 0 := fun _ => by norm_num [H, H1mat]
  have hH2_nz : ∀ z, H 2 z ≠ 0 := fun z h0 => by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h0
    norm_num [H, H2mat] at this
  have hP_nz : ∀ z, P z ≠ 0 := fun z h0 => by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h0
    norm_num [P, H0mat] at this
  have hQ_pos : 0 < volume (cylOpenSet unitBall2 1) := by
    have hprod_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
        (unitBall2 ×ˢ Ioo 0 1) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      have hb : volume unitBall2 ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).ne'
      have hi : volume (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo, sub_zero]; simp
      exact pos_iff_ne_zero.mpr (mul_ne_zero hb hi)
    have he := (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ).measure_preimage
      (s := cylOpenSet unitBall2 1)
      (isOpen_cylOpenSet hΩ.isOpen 1).measurableSet.nullMeasurableSet
    have hpre : WithLp.toLp 2 ⁻¹' cylOpenSet unitBall2 1 = unitBall2 ×ˢ Ioo 0 1 := by
      ext ⟨x, t⟩; simp [cylOpenSet_def]
    rw [← he, hpre]
    exact hprod_pos
  have hQ_lt : volume (cylOpenSet unitBall2 1) < ⊤ :=
    (isBounded_cylOpenSet hΩ.isBounded 1).measure_lt_top
  have hVQ_pos : 0 < (volume (cylOpenSet unitBall2 1)).toReal :=
    ENNReal.toReal_pos hQ_pos.ne' hQ_lt.ne
  have hu_int_pos :
      0 < ∫ z in cylOpenSet unitBall2 1, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s₀ * φ z) := by
    have hint_u : IntegrableOn (fun z => ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s₀ * φ z))
        (cylOpenSet unitBall2 1) volume :=
      integrable_exp_weight_norm_sq hΩ s₀ hφ (h1ValVec_memLp u)
    have hint_c : IntegrableOn (fun _ : SpaceTime 2 => Real.exp (-2))
        (cylOpenSet unitBall2 1) volume :=
      integrableOn_const (hs := hQ_lt.ne)
    have hmono : ∫ z in cylOpenSet unitBall2 1, Real.exp (-2) ≤
        ∫ z in cylOpenSet unitBall2 1, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s₀ * φ z) := by
      refine integral_mono_ae hint_c hint_u ?_
      filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen 1).measurableSet, hu_val]
        with z hz hzv
      have hzt : 0 < z.snd ∧ z.snd < 1 := (mem_cylOpenSet_iff.mp hz).2
      have hexp1 : Real.exp (-2) ≤ g z ^ 2 := by
        dsimp only [g]
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
        exact Real.exp_le_exp.mpr (by linarith only [hzt.2])
      have hexp2 : 1 ≤ Real.exp (2 * s₀ * φ z) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hs₀.le) hzt.1.le)
      rw [hzv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        norm_sq_e0Vec2, mul_one]
      have hnn : 0 ≤ Real.exp (-z.snd) ^ 2 := sq_nonneg _
      nlinarith [hexp1, hexp2, hnn]
    have hconst_pos : 0 < ∫ _ in cylOpenSet unitBall2 1, Real.exp (-2) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
      exact mul_pos hVQ_pos (Real.exp_pos _)
    linarith only [hmono, hconst_pos]
  have hF_int_pos :
      0 < ∫ z in cylOpenSet unitBall2 1, ‖F z‖ ^ 2 * Real.exp (2 * s₀ * φ z) := by
    have hint_F : IntegrableOn (fun z => ‖F z‖ ^ 2 * Real.exp (2 * s₀ * φ z))
        (cylOpenSet unitBall2 1) volume :=
      integrable_exp_weight_norm_sq hΩ s₀ hφ hF_mem
    have hH0e_norm : ‖H0mat.toEuclideanLin e0Vec2‖ ^ 2 = 17 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [toEuclideanLin_apply, Fin.sum_univ_two, H0mat, e0Vec2_zero, e0Vec2_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      norm_num
    have hint_c : IntegrableOn (fun _ : SpaceTime 2 => (17 / 4 : ℝ) * Real.exp (-2))
        (cylOpenSet unitBall2 1) volume :=
      integrableOn_const (hs := hQ_lt.ne)
    have hmono : ∫ z in cylOpenSet unitBall2 1, (17 / 4 : ℝ) * Real.exp (-2) ≤
        ∫ z in cylOpenSet unitBall2 1, ‖F z‖ ^ 2 * Real.exp (2 * s₀ * φ z) := by
      refine integral_mono_ae hint_c hint_F ?_
      filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen 1).measurableSet] with z hz
      have hzt : 0 < z.snd ∧ z.snd < 1 := (mem_cylOpenSet_iff.mp hz).2
      have hexp1 : Real.exp (-2) ≤ g z ^ 2 := by
        dsimp only [g]
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
        exact Real.exp_le_exp.mpr (by linarith only [hzt.2])
      have hexp2 : 1 ≤ Real.exp (2 * s₀ * φ z) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hs₀.le) hzt.1.le)
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, hH0e_norm]
      have hnn : 0 ≤ Real.exp (-z.snd) ^ 2 := sq_nonneg _
      nlinarith [hexp1, hexp2, hnn]
    have hconst_pos : 0 < ∫ _ in cylOpenSet unitBall2 1, (17 / 4 : ℝ) * Real.exp (-2) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
      exact mul_pos hVQ_pos (mul_pos (by norm_num) (Real.exp_pos _))
    linarith only [hmono, hconst_pos]
  exact ⟨unitBall2, hΩ, 1, hT, H, hH, hSymm, P, hP, φ, hφ, 3 / 2, hCond, u, F,
    hH0_nd, hH1_nd, hH2_nz, hP_nz, hF_mem, hsys, c, C, s₀, hc, hC, hs₀, hu_int_pos, hF_int_pos⟩

/-- Joint non-vacuity witness for `observability_inequality` (Theorem 2): on `Ω = ball 0 1 ⊂ ℝ²`
and `T = 6`, all hypotheses `(1.6)–(1.8)` hold simultaneously for non-diagonal `H⁰, H¹`, nonzero
`H²`, nonzero `P = H⁰`, `η(x) = x₀`, and nonzero smooth `u(x, t) = exp (-t) e₀` satisfying
`Lu = 0`, yielding `0 < ∫_Ω ‖u(·, 0)‖²` and `0 < ∫_{∂Ω × (0, T)} ‖u‖²`. -/
theorem observability_nonvacuous_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
      (T : ℝ) (_hT : 0 < T)
      (H : Fin 3 → SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (_hH : ∀ k : Fin 3, IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
      (_hSymm : ∀ k : Fin 3, ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
      (P : SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (_hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
      (η : EuclideanSpace ℝ (Fin 2) → ℝ) (_hη : IsC1OnClosure Ω η)
      (δ₀ δ₁ M : ℝ)
      (_hEta : ObservabilityEtaCond Ω T H η δ₀)
      (_hH0 : H0CoerciveCond Ω T H δ₁ M)
      (_hTime : ObservabilityTimeCond Ω η δ₀ M T)
      (u : H1Cyl hΩ.isOpen T 2),
      (∀ z, H 0 z 0 1 ≠ 0) ∧ (∀ z, H 1 z 0 1 ≠ 0) ∧ (∀ z, H 2 z ≠ 0) ∧ (∀ z, P z ≠ 0) ∧
      SatisfiesSystem hΩ.isOpen T H P 0 u ∧
      0 < ∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2 ∧
      0 < ∫ p, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T := by
  let H0mat : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1 / 2; 1 / 2, 2]
  let H1mat : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  let H2mat : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  let H : Fin 3 → SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k _ => ![H0mat, H1mat, H2mat] k
  let P : SpaceTime 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => H0mat
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
  have hΩ := isSmoothBoundedDomain_unitBall2
  have hT : (0 : ℝ) < 6 := by norm_num
  have hH : ∀ k : Fin 3, IsC1MatrixOnClosure (cylOpenSet unitBall2 6) (H k) := fun k =>
    isC1MatrixOnClosure_const _ _
  have hSymm : ∀ k : Fin 3, ∀ z ∈ closure (cylOpenSet unitBall2 6), (H k z).IsSymm := by
    intro k _ _
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H, H0mat, H1mat, H2mat]
  have hP : IsLInfMatrixOn (cylOpenSet unitBall2 6) P := isLInfMatrixOn_const hΩ 6 H0mat
  let hη_proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hη_eq : η = hη_proj := by funext x; rfl
  have hη : IsC1OnClosure unitBall2 η := by
    rw [isC1OnClosure_iff]
    exact ⟨univ, isOpen_univ, subset_univ _, hη_eq ▸ hη_proj.contDiff.contDiffOn⟩
  have hEta : ObservabilityEtaCond unitBall2 6 H η 1 := by
    rw [observabilityEtaCond_def]
    refine ⟨one_pos, fun z _ v => ?_⟩
    have hfd : fderiv ℝ η z.fst = hη_proj := by rw [hη_eq]; exact hη_proj.fderiv
    have hsum : (∑ k : Fin 2, fderiv ℝ η z.fst (EuclideanSpace.single k 1) • H k.succ z) =
        H1mat := by
      rw [Fin.sum_univ_two, hfd]
      simp [hη_proj, H]
    rw [hsum]
    dsimp only [H1mat]
    rw [quad_form_of2, norm_sq_vec2]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hH0 : H0CoerciveCond unitBall2 6 H (3 / 2 : ℝ) (5 / 2 : ℝ) := by
    rw [h0CoerciveCond_def]
    refine ⟨by norm_num, by norm_num, fun z _ v => ?_⟩
    change (3 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪H0mat.toEuclideanLin v, v⟫_ℝ ∧
      ⟪H0mat.toEuclideanLin v, v⟫_ℝ ≤ (5 / 2 : ℝ) * ‖v‖ ^ 2
    dsimp only [H0mat]
    rw [quad_form_of2, norm_sq_vec2]
    exact ⟨by nlinarith [sq_nonneg (v 0 + v 1)], by nlinarith [sq_nonneg (v 0 - v 1)]⟩
  have hTime : ObservabilityTimeCond unitBall2 η 1 (5 / 2 : ℝ) 6 := by
    rw [observabilityTimeCond_def]
    have himg_ne : (η '' closure unitBall2).Nonempty :=
      ⟨η 0, mem_image_of_mem η (subset_closure (Metric.mem_ball_self zero_lt_one))⟩
    have hcl_ball : closure unitBall2 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hbounds : ∀ y ∈ η '' closure unitBall2, (-1 : ℝ) ≤ y ∧ y ≤ 1 := by
      rintro y ⟨x, hx, rfl⟩
      have hx' := hcl_ball hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx'
      have habs : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hx'
      exact abs_le.mp habs
    have hinf : -1 ≤ sInf (η '' closure unitBall2) := le_csInf himg_ne fun y hy => (hbounds y hy).1
    have hsup : sSup (η '' closure unitBall2) ≤ 1 := csSup_le himg_ne fun y hy => (hbounds y hy).2
    nlinarith
  let hφ_proj : SpaceTime 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toContinuousLinearMap
  let g : SpaceTime 2 → ℝ := fun z => Real.exp (-z.snd)
  have hg_eq : g = fun z => Real.exp (-hφ_proj z) := by funext z; rfl
  have hg_cd : ContDiff ℝ 1 g := by
    rw [hg_eq]
    exact hφ_proj.contDiff.neg.exp
  have hg_deriv : ∀ z : SpaceTime 2,
      fderiv ℝ g z (stDir 0) = -g z ∧ ∀ k : Fin 2, fderiv ℝ g z (stDir k.succ) = 0 := fun z => by
    have hlin : HasFDerivAt (fun w : SpaceTime 2 => -hφ_proj w) (-hφ_proj) z :=
      hφ_proj.hasFDerivAt.neg
    have hfd : fderiv ℝ g z = (Real.exp (-hφ_proj z)) • (-hφ_proj) := by
      rw [hg_eq]
      exact hlin.exp.fderiv
    refine ⟨?_, fun k => ?_⟩
    · rw [hfd]; simp [hφ_proj, stDir_zero, g]
    · rw [hfd]; simp [hφ_proj, stDir_succ]
  obtain ⟨u, hu_val, hu_par, hu_time⟩ := exists_h1Cyl_e0_of_smooth hΩ hT hg_cd
  have hsys : SatisfiesSystem hΩ.isOpen 6 H P 0 u := by
    rw [satisfiesSystem_iff]
    filter_upwards [hu_val, hu_par 0, hu_par 1, hu_par 2] with z hzv hz0 hz1 hz2
    rw [hyperbolicOp_def, Fin.sum_univ_succ, Fin.sum_univ_two,
      show (Fin.succ 0 : Fin 3) = 1 from rfl, show (Fin.succ 1 : Fin 3) = 2 from rfl]
    have h0_eq : (H 0 z).toEuclideanLin (h1PartialVec u 0 z) =
        (-g z) • H0mat.toEuclideanLin e0Vec2 := by
      rw [hz0, (hg_deriv z).1, map_smul]; rfl
    have h1_eq : (H 1 z).toEuclideanLin (h1PartialVec u 1 z) = 0 := by
      rw [hz1, show (1 : Fin 3) = Fin.succ 0 from rfl, (hg_deriv z).2 0, zero_smul, map_zero]
    have h2_eq : (H 2 z).toEuclideanLin (h1PartialVec u 2 z) = 0 := by
      rw [hz2, show (2 : Fin 3) = Fin.succ 1 from rfl, (hg_deriv z).2 1, zero_smul, map_zero]
    have hP_eq : (P z).toEuclideanLin (h1ValVec u z) = g z • H0mat.toEuclideanLin e0Vec2 := by
      rw [hzv, map_smul]
    rw [h0_eq, h1_eq, h2_eq, hP_eq]
    simp only [add_zero, Pi.zero_apply, ← add_smul, neg_add_cancel, zero_smul]
  have hE0_eq : ∫ x in unitBall2, ‖h1TimeTrace hΩ 6 0 u x‖ ^ 2 = (volume unitBall2).toReal := by
    have hae : (fun x => ‖h1TimeTrace hΩ 6 0 u x‖ ^ 2) =ᵐ[volume.restrict unitBall2]
        fun _ => (1 : ℝ) := by
      filter_upwards [hu_time 0 ⟨le_rfl, hT.le⟩] with x hx
      rw [hx]
      dsimp only [g]
      rw [mkST_snd, neg_zero, Real.exp_zero, one_smul, norm_sq_e0Vec2]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hE0_pos : 0 < ∫ x in unitBall2, ‖h1TimeTrace hΩ 6 0 u x‖ ^ 2 := by
    rw [hE0_eq]
    exact volume_unitBall2_toReal_pos
  obtain ⟨C, _, hobs⟩ := observability_inequality hΩ hT hH hSymm hP hη hEta hH0 hTime
  have hsqrt_le := hobs u hsys
  have hlat_pos : 0 < ∫ p, ‖h1LatTrace hΩ 6 u p‖ ^ 2 ∂latMeasure unitBall2 6 := by
    have hnn : 0 ≤ ∫ p, ‖h1LatTrace hΩ 6 u p‖ ^ 2 ∂latMeasure unitBall2 6 :=
      integral_nonneg fun _ => sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      rw [← h0, Real.sqrt_zero, mul_zero] at hsqrt_le
      have hsp := Real.sqrt_pos.mpr hE0_pos
      linarith only [hsqrt_le, hsp]
    · exact hpos
  refine ⟨unitBall2, hΩ, 6, hT, H, hH, hSymm, P, hP, η, hη, 1, 3 / 2, 5 / 2,
    hEta, hH0, hTime, u, fun _ => by norm_num [H, H0mat], fun _ => by norm_num [H, H1mat],
    fun _ h0 => by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h0
      norm_num [H, H2mat] at this,
    fun _ h0 => by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h0
      norm_num [P, H0mat] at this,
    hsys, hE0_pos, hlat_pos⟩

end DisproofsAndWitnesses

end Papers.arxiv_2110_12465
