module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderWinding
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.OmegaBarriers
public import Papers.arxiv_2112_00073.OmegaConnectors
public import Papers.arxiv_2112_00073.OmegaNullclines
public import Papers.arxiv_2112_00073.ThetaConnectorsNeg
public import Papers.arxiv_2112_00073.ThetaNullclines

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2112_00073.CylinderFlows
import Papers.arxiv_2112_00073.DiracBoundStates
import Papers.arxiv_2112_00073.ParametricSaddleSmoothness

/-!
# `C¹` Regularity and Derivative Bounds for `λ_N(E)` and `E_N(λ)`

This module proves Propositions 3.26 and 3.27 from Section 3.6 of Kiessling, Ling, and
Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Proposition 3.26 (`\label{lambda c1 prop}`)**: for any `a > 0`, `κ ≠ 0`, `N : ℤ`, and
   `E₀ ∈ [0, 1]`, the `Θ`-connector eigenvalue `E ↦ thetaConnectorLam a E κ N` is `C¹` at `E₀`
   (hence `C¹` on `[0, 1]`) and satisfies `|deriv (fun E ↦ thetaConnectorLam a E κ N) E₀| < a`.
2. **Proposition 3.27 (`\label{E c1 prop}`)**: for any `a > 0` and any `Ω`-connector pair
   `(λ₀, E₀)` with `E₀ ∈ (0, 1)`, the `Ω`-connector energy `λ ↦ omegaConnectorEnergy a γ κ λ N`
   is `C¹` at `λ₀` with `|deriv (fun λ ↦ omegaConnectorEnergy a γ κ λ N) λ₀| < 1 / a`, and in
   particular on the admissible negative-`λ` regime (`N ≥ 0`) and positive-`λ` regime (`N ≥ 1`).

## Main declarations

* `thetaConnectorLam_contDiffAt_deriv`, `thetaConnectorLam_contDiffOn`.
* `omegaConnectorEnergy_contDiffAt_deriv`, `omegaConnectorEnergy_neg_contDiffOn`,
  `omegaConnectorEnergy_pos_contDiffOn`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.6:
  Propositions `\label{lambda c1 prop}` (Prop. 3.26) and `\label{E c1 prop}` (Prop. 3.27).
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Implicit Function Extraction and Integral Comparison Helpers -/

private lemma isInvertible_real_of_apply_one_ne_zero {T : ℝ →L[ℝ] ℝ} (hT : T 1 ≠ 0) :
    T.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ T 1 * x
      invFun := fun y ↦ y / T 1
      left_inv := fun x ↦ by field_simp [hT]
      right_inv := fun y ↦ by field_simp [hT]
      map_add' := fun x y ↦ by ring
      map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_id.div_const (T 1) }
  refine ⟨e, ContinuousLinearMap.ext fun x ↦ ?_⟩
  change T 1 * x = T x
  calc
    T 1 * x = x • T 1 := by simp [smul_eq_mul, mul_comm]
    _ = T (x • 1) := (T.map_smul x 1).symm
    _ = T x := by simp

private lemma ift_deriv_of_contDiffAt
    {Φ : ℝ × ℝ → ℝ} {x₀ y₀ d₁ d₂ : ℝ}
    (hΦ_cd : ContDiffAt ℝ 1 Φ (x₀, y₀)) (hΦ₀ : Φ (x₀, y₀) = 0)
    (hd₁ : fderiv ℝ Φ (x₀, y₀) (1, 0) = d₁)
    (hd₂ : fderiv ℝ Φ (x₀, y₀) (0, 1) = d₂) (hd₂_ne : d₂ ≠ 0)
    {P : ℝ → Prop} (hP_open : IsOpen {y | P y}) (hPy₀ : P y₀)
    {F : ℝ → ℝ} (h_uniq : ∀ x y, P y → Φ (x, y) = 0 → y = F x) :
    ContDiffAt ℝ 1 F x₀ ∧ deriv F x₀ = -d₁ / d₂ := by
  have if₂ : (fderiv ℝ Φ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    isInvertible_real_of_apply_one_ne_zero (by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hd₂]
        using hd₂_ne)
  have pn : (1 : ℕ∞ω) ≠ 0 := by decide
  let ψ : ℝ → ℝ := hΦ_cd.implicitFunction pn if₂
  have hψ_cd : ContDiffAt ℝ 1 ψ x₀ := hΦ_cd.contDiffAt_implicitFunction pn if₂
  have hψ_self : ψ x₀ = y₀ := hΦ_cd.implicitFunction_apply_self pn if₂
  have hψ_eq0 : ∀ᶠ x in 𝓝 x₀, Φ (x, ψ x) = 0 := by
    have h := hΦ_cd.eventually_apply_implicitFunction pn if₂
    simpa [hΦ₀] using h
  have hψ_P : ∀ᶠ x in 𝓝 x₀, P (ψ x) := by
    have hcont : ContinuousAt ψ x₀ := hψ_cd.continuousAt
    have hmem : {y | P y} ∈ 𝓝 (ψ x₀) := by rw [hψ_self]; exact hP_open.mem_nhds hPy₀
    exact hcont.preimage_mem_nhds hmem
  have hψ_F : ψ =ᶠ[𝓝 x₀] F := by
    filter_upwards [hψ_eq0, hψ_P] with x hx0 hxP
    exact h_uniq x (ψ x) hxP hx0
  have hF_cd : ContDiffAt ℝ 1 F x₀ := hψ_cd.congr_of_eventuallyEq hψ_F.symm
  have hψ_diff : DifferentiableAt ℝ ψ x₀ := hψ_cd.differentiableAt (by decide)
  have hΦ_cd' : ContDiffAt ℝ 1 Φ (x₀, ψ x₀) := by rwa [hψ_self]
  have hcomp_deriv : HasDerivAt (fun x ↦ Φ (x, ψ x)) (d₁ + deriv ψ x₀ * d₂) x₀ := by
    have hpair : HasDerivAt (fun x ↦ (x, ψ x)) ((1 : ℝ), deriv ψ x₀) x₀ :=
      (hasDerivAt_id x₀).prodMk hψ_diff.hasDerivAt
    have hΦ_d := (hΦ_cd'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x₀ hpair
    have heq_vec : ((1 : ℝ), deriv ψ x₀) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        deriv ψ x₀ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    refine hΦ_d.congr_deriv ?_
    calc
      fderiv ℝ Φ (x₀, ψ x₀) (1, deriv ψ x₀)
          = fderiv ℝ Φ (x₀, y₀) (1, deriv ψ x₀) := by rw [hψ_self]
      _ = fderiv ℝ Φ (x₀, y₀) ((1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
            deriv ψ x₀ • ((0 : ℝ), (1 : ℝ))) := by rw [← heq_vec]
      _ = d₁ + deriv ψ x₀ * d₂ := by
            rw [map_add, map_smul, map_smul, hd₁, hd₂, one_smul, smul_eq_mul]
  have hzero_deriv : HasDerivAt (fun x ↦ Φ (x, ψ x)) 0 x₀ :=
    (hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq hψ_eq0
  have hsum_zero : d₁ + deriv ψ x₀ * d₂ = 0 := hcomp_deriv.unique hzero_deriv
  have hderiv_ψ : deriv ψ x₀ = -d₁ / d₂ := by
    rw [eq_div_iff hd₂_ne]
    linarith
  have hderiv_F : deriv F x₀ = deriv ψ x₀ := hψ_F.symm.deriv_eq
  exact ⟨hF_cd, hderiv_F.trans hderiv_ψ⟩

private lemma integral_union_Iic_Ici {f : ℝ → ℝ} {v₁ v₂ : ℝ}
    (h1 : IntegrableOn f (Set.Iic 0)) (h2 : IntegrableOn f (Set.Ici 0))
    (hv₁ : v₁ = ∫ s in Set.Iic 0, f s) (hv₂ : v₂ = -∫ s in Set.Ici 0, f s) :
    Integrable f ∧ v₁ - v₂ = ∫ s : ℝ, f s := by
  have h1' : IntegrableOn f (Set.Iio 0) := h1.mono_set Iio_subset_Iic_self
  have huniv : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iio_union_Ici
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← huniv]
    exact h1'.union h2
  have hsplit : (∫ s in Set.Iio 0, f s) + (∫ s in Set.Ici 0, f s) = ∫ s : ℝ, f s := by
    rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici h1' h2,
      huniv, setIntegral_univ]
  have hiic : ∫ s in Set.Iic 0, f s = ∫ s in Set.Iio 0, f s :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  refine ⟨hint, ?_⟩
  rw [hv₁, hv₂, hiic, ← hsplit]
  ring

private lemma integral_pos_of_nonneg_of_pos_on_Icc {f : ℝ → ℝ}
    (hf_int : Integrable f) (hf_cont : Continuous f) (hf_nn : ∀ s : ℝ, 0 ≤ f s)
    {a b : ℝ} (hab : a < b) (hf_pos : ∀ s ∈ Set.Icc a b, 0 < f s) :
    0 < ∫ s : ℝ, f s := by
  obtain ⟨s₀, hs₀_mem, hs₀⟩ := isCompact_Icc.exists_isMinOn
    (⟨a, le_rfl, hab.le⟩ : (Set.Icc a b).Nonempty) hf_cont.continuousOn
  have hc : 0 < f s₀ := hf_pos s₀ hs₀_mem
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f s₀) (Set.Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hmono : ∫ _ in Set.Icc a b, f s₀ ≤ ∫ s in Set.Icc a b, f s :=
    setIntegral_mono_on hconst_int hf_int.integrableOn measurableSet_Icc
      (fun s hs ↦ hs₀ hs)
  have hval : ∫ _ in Set.Icc a b, f s₀ = (b - a) * f s₀ := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  have hle_univ : ∫ s in Set.Icc a b, f s ≤ ∫ s : ℝ, f s :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  have hpos_ba : 0 < (b - a) * f s₀ := mul_pos (sub_pos.mpr hab) hc
  linarith

private lemma abs_integral_lt_of_norm_lt_on_Icc {f g : ℝ → ℝ}
    (hf_int : Integrable f) (hg_int : Integrable g)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (h_le : ∀ s : ℝ, |f s| ≤ g s)
    {a b : ℝ} (hab : a < b) (h_lt : ∀ s ∈ Set.Icc a b, |f s| < g s) :
    |∫ s : ℝ, f s| < ∫ s : ℝ, g s := by
  have h1 : |∫ s : ℝ, f s| ≤ ∫ s : ℝ, |f s| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hdiff_cont : Continuous (fun s ↦ g s - |f s|) := hg_cont.sub hf_cont.abs
  have hdiff_int : Integrable (fun s ↦ g s - |f s|) := hg_int.sub hf_int.abs
  have hdiff_pos : 0 < ∫ s : ℝ, (g s - |f s|) :=
    integral_pos_of_nonneg_of_pos_on_Icc hdiff_int hdiff_cont
      (fun s ↦ sub_nonneg.mpr (h_le s)) hab (fun s hs ↦ sub_pos.mpr (h_lt s hs))
  rw [integral_sub hg_int hf_int.abs] at hdiff_pos
  linarith

/-! ### 2. `C¹` Regularity and Derivative Bound for `λ_N(E)` (Proposition 3.26) -/

private lemma contDiff_theta_g (a κ : ℝ) :
    ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ thetaFieldRHS a q.1.1 κ q.1.2 q.2.1 q.2.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ thetaFieldRHS a q.1.1 κ q.1.2 q.2.1 q.2.2) =
      fun q ↦ -2 * a * Real.sin q.2.1 * Real.cos q.2.1 * Real.cos q.2.2 +
        2 * a * q.1.1 * Real.sin q.2.1 ^ 2 * Real.sin q.2.2 - 2 * κ * Real.sin q.2.2 +
        2 * q.1.2 * Real.sin q.2.1 := funext fun q ↦ thetaFieldRHS_def _ _ _ _ _ _
  rw [heq]
  have hE : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hlam : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hsθ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.sin q.2.1) :=
    Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)
  have hcθ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.cos q.2.1) :=
    Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)
  have hsΘ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.sin q.2.2) :=
    Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)
  have hcΘ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.cos q.2.2) :=
    Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)
  exact (((((contDiff_const.mul hsθ).mul hcθ).mul hcΘ).add
    (((contDiff_const.mul hE).mul (hsθ.pow 2)).mul hsΘ)).sub
    (contDiff_const.mul hsΘ)).add ((contDiff_const.mul hlam).mul hsθ)

private lemma clm_lin_prod_apply (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) p =
      c₁ * p.1 + c₂ * p.2 := rfl

private lemma fderiv_thetaFieldRHS_param (a κ θ Θ : ℝ) (p₀ dp : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ thetaFieldRHS a p.1 κ p.2 θ Θ) p₀ dp =
      2 * a * Real.sin θ ^ 2 * Real.sin Θ * dp.1 + 2 * Real.sin θ * dp.2 := by
  let c₀ : ℝ := -2 * a * Real.sin θ * Real.cos θ * Real.cos Θ - 2 * κ * Real.sin Θ
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (2 * a * Real.sin θ ^ 2 * Real.sin Θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq : (fun p : ℝ × ℝ ↦ thetaFieldRHS a p.1 κ p.2 θ Θ) = fun p ↦ c₀ + L p := by
    ext p
    rw [thetaFieldRHS_def]
    dsimp only [c₀, L]
    rw [clm_lin_prod_apply]
    ring
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ thetaFieldRHS a p.1 κ p.2 θ Θ) L p₀ := by
    rw [heq]
    exact (hasFDerivAt_const c₀ p₀).add L.hasFDerivAt |>.congr_fderiv (by simp)
  rw [hd.fderiv]
  exact clm_lin_prod_apply _ _ dp

private lemma mem_thetaFlow_I (a E κ μ : ℝ) : μ ∈ (thetaFlow a E κ).I := by
  simp [thetaFlow_I]

/-- General Proposition 3.26 (`\label{lambda c1 prop}`): at any `Θ`-saddles connector `(E₀, λ₀)`
with `a > 0`, `κ ≠ 0`, `N : ℤ`, `E ↦ thetaConnectorLam a E κ N` is `C¹` at `E₀` with
`|deriv (fun E ↦ thetaConnectorLam a E κ N) E₀| < a`. -/
theorem thetaConnectorLam_contDiffAt_deriv_of_conn {a κ E₀ lam₀ : ℝ} {N : ℤ}
    (ha : 0 < a) (hκ : κ ≠ 0)
    (hconn : IsSaddlesConnector (thetaFlow a E₀ κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam₀) N) :
    ContDiffAt ℝ 1 (fun E ↦ thetaConnectorLam a E κ N) E₀ ∧
      |deriv (fun E ↦ thetaConnectorLam a E κ N) E₀| < a := by
  let g : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p θ Θ ↦ thetaFieldRHS a p.1 κ p.2 θ Θ
  let yMinus : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦
    unstableSaddleOrbit (thetaFlow a p.1 κ) thetaOfTau (thetaSMinus κ) (-p.2) τ
  let yPlus : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦
    stableSaddleOrbit (thetaFlow a p.1 κ) thetaOfTau (thetaSPlus κ) (-p.2) τ - 2 * Real.pi * N
  let sMinus : (ℝ × ℝ) → ℝ := fun p ↦ thetaSMinus κ (-p.2)
  let sPlus : (ℝ × ℝ) → ℝ := fun p ↦ thetaSPlus κ (-p.2) - 2 * Real.pi * N
  have hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) :=
    contDiff_theta_g a κ
  have hx_cont : Continuous thetaOfTau :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_thetaOfTau τ).continuousAt
  have hsMinus_cd : ContDiffOn ℝ 1 sMinus Set.univ := by
    have heq : sMinus = fun _ ↦ if 0 < κ then (0 : ℝ) else Real.pi :=
      funext fun p ↦ thetaSMinus_def κ (-p.2)
    rw [heq]
    exact contDiffOn_const
  have hsPlus_cd : ContDiffOn ℝ 1 sPlus Set.univ := by
    have heq : sPlus = fun _ ↦ (if 0 < κ then -Real.pi else 0) - 2 * Real.pi * N :=
      funext fun p ↦ congrArg (· - 2 * Real.pi * N) (thetaSPlus_def κ (-p.2))
    rw [heq]
    exact contDiffOn_const
  have hg_zero_minus : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), g p 0 (sMinus p) = 0 := fun p _ ↦ by
    have heq := (thetaFlow_hasCylinderEquilibria a p.1 hκ).eq_left_iff (-p.2)
      (mem_thetaFlow_I a p.1 κ (-p.2)) (sMinus p) |>.mpr (Or.inr rfl)
    simpa [g, sMinus, thetaFlow_xMinus, thetaFlow_g] using heq
  have hg_zero_plus : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), g p Real.pi (sPlus p) = 0 := fun p _ ↦ by
    have hreg := thetaFlow_isCylinderReg a p.1 κ
    have hmem := mem_thetaFlow_I a p.1 κ (-p.2)
    have heq0 := (thetaFlow_hasCylinderEquilibria a p.1 hκ).eq_right_iff (-p.2) hmem
      (thetaSPlus κ (-p.2)) |>.mpr (Or.inl rfl)
    rw [thetaFlow_xPlus] at heq0
    have hper := (hreg.g_periodic (-p.2) hmem Real.pi).int_mul (-N) (thetaSPlus κ (-p.2))
    have harg : thetaSPlus κ (-p.2) + ((-N : ℤ) : ℝ) * (2 * Real.pi) = sPlus p := by
      dsimp [sPlus]; push_cast; ring
    rw [harg] at hper
    simpa [g, thetaFlow_g] using hper.trans heq0
  have hg_neg : deriv (g (E₀, lam₀) 0) (sMinus (E₀, lam₀)) < 0 := by
    have h := (thetaFlow_hasCylinderEquilibria a E₀ hκ).deriv_sMinus_neg (-lam₀)
      (mem_thetaFlow_I a E₀ κ (-lam₀))
    rw [thetaFlow_xMinus, deriv_thetaFlow_g_theta] at h
    dsimp only [g, sMinus]
    rwa [deriv_thetaFieldRHS_theta_var]
  have hg_pos : 0 < deriv (g (E₀, lam₀) Real.pi) (sPlus (E₀, lam₀)) := by
    have hreg := thetaFlow_isCylinderReg a E₀ κ
    have hmem := mem_thetaFlow_I a E₀ κ (-lam₀)
    have h := (thetaFlow_hasCylinderEquilibria a E₀ hκ).deriv_sPlus_pos (-lam₀) hmem
    have hper := deriv_shift_periodic hreg hmem Real.pi (thetaSPlus κ (-lam₀)) (-N)
    have harg : thetaSPlus κ (-lam₀) + 2 * Real.pi * ((-N : ℤ) : ℝ) = sPlus (E₀, lam₀) := by
      dsimp [sPlus]; push_cast; ring
    rw [thetaFlow_xPlus] at h
    rw [harg] at hper
    rw [← hper, deriv_thetaFlow_g_theta] at h
    dsimp only [g]
    rwa [deriv_thetaFieldRHS_theta_var]
  have hyMinus_deriv : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ∀ τ : ℝ,
      HasDerivAt (yMinus p) (g p (thetaOfTau τ) (yMinus p τ)) τ := fun p _ τ ↦ by
    have hd := unstableSaddleOrbit_hasDerivAt (thetaFlow_isCylinderReg a p.1 κ)
      (thetaOfTau_isBaseFlow a p.1 κ) (thetaFlow_hasCylinderEquilibria a p.1 hκ)
      (mem_thetaFlow_I a p.1 κ (-p.2)) τ
    simpa [yMinus, g, thetaFlow_g] using hd
  have hyMinus_bot : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), Tendsto (yMinus p) atBot (𝓝 (sMinus p)) :=
    fun p _ ↦ unstableSaddleOrbit_tendsto (thetaFlow_isCylinderReg a p.1 κ)
      (thetaOfTau_isBaseFlow a p.1 κ) (thetaFlow_hasCylinderEquilibria a p.1 hκ)
      (mem_thetaFlow_I a p.1 κ (-p.2))
  have hyPlus_deriv : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ∀ τ : ℝ,
      HasDerivAt (yPlus p) (g p (thetaOfTau τ) (yPlus p τ)) τ := fun p _ τ ↦ by
    have hreg := thetaFlow_isCylinderReg a p.1 κ
    have hmem := mem_thetaFlow_I a p.1 κ (-p.2)
    have hd := (stableSaddleOrbit_hasDerivAt hreg (thetaOfTau_isBaseFlow a p.1 κ)
      (thetaFlow_hasCylinderEquilibria a p.1 hκ) hmem τ).sub_const (2 * Real.pi * N)
    have hper := (hreg.g_periodic (-p.2) hmem (thetaOfTau τ)).int_mul (-N)
      (stableSaddleOrbit (thetaFlow a p.1 κ) thetaOfTau (thetaSPlus κ) (-p.2) τ)
    have harg : stableSaddleOrbit (thetaFlow a p.1 κ) thetaOfTau (thetaSPlus κ) (-p.2) τ +
        ((-N : ℤ) : ℝ) * (2 * Real.pi) = yPlus p τ := by
      dsimp [yPlus]; push_cast; ring
    rw [harg] at hper
    simp only [thetaFlow_g, neg_neg] at hper hd
    exact hd.congr_deriv hper.symm
  have hyPlus_top : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), Tendsto (yPlus p) atTop (𝓝 (sPlus p)) :=
    fun p _ ↦ (stableSaddleOrbit_tendsto (thetaFlow_isCylinderReg a p.1 κ)
      (thetaOfTau_isBaseFlow a p.1 κ) (thetaFlow_hasCylinderEquilibria a p.1 hκ)
      (mem_thetaFlow_I a p.1 κ (-p.2))).sub_const (2 * Real.pi * N)
  obtain ⟨hM_cd, hM_var⟩ := unstable_manifold_c1_variational isOpen_univ (mem_univ (E₀, lam₀))
    hg_smooth hx_cont tendsto_thetaOfTau_atBot hsMinus_cd hg_zero_minus hg_neg
    hyMinus_deriv hyMinus_bot
  obtain ⟨hP_cd, hP_var⟩ := stable_manifold_c1_variational isOpen_univ (mem_univ (E₀, lam₀))
    hg_smooth hx_cont tendsto_thetaOfTau_atTop hsPlus_cd hg_zero_plus hg_pos
    hyPlus_deriv hyPlus_top
  let Φ : ℝ × ℝ → ℝ := fun p ↦ yMinus p 0 - yPlus p 0
  have hΦ_cd : ContDiffAt ℝ 1 Φ (E₀, lam₀) := hM_cd.sub hP_cd
  have hΦ₀ : Φ (E₀, lam₀) = 0 := by
    dsimp only [Φ, yMinus, yPlus]
    linarith [hconn 0]
  have hy_eq₀ : yPlus (E₀, lam₀) = yMinus (E₀, lam₀) := by
    ext τ
    dsimp only [yMinus, yPlus]
    linarith [hconn τ]
  let Θ₀ : ℝ → ℝ := yMinus (E₀, lam₀)
  let P : ℝ → ℝ := fun r ↦ deriv (g (E₀, lam₀) (thetaOfTau r)) (Θ₀ r)
  let U : ℝ → ℝ := fun s ↦ Real.exp (∫ r in s..0, P r)
  have hΦ_fderiv : ∀ dp : ℝ × ℝ,
      fderiv ℝ Φ (E₀, lam₀) dp =
        fderiv ℝ (fun p ↦ yMinus p 0) (E₀, lam₀) dp -
          fderiv ℝ (fun p ↦ yPlus p 0) (E₀, lam₀) dp := fun dp ↦ by
    have hd := (hM_cd.differentiableAt (by decide)).hasFDerivAt.sub
      (hP_cd.differentiableAt (by decide)).hasFDerivAt
    change fderiv ℝ ((fun p ↦ yMinus p 0) - fun p ↦ yPlus p 0) (E₀, lam₀) dp = _
    rw [hd.fderiv]
    rfl
  obtain ⟨hIic_lam, hM_lam⟩ := hM_var (0, 1)
  obtain ⟨hIci_lam, hP_lam⟩ := hP_var (0, 1)
  rw [hy_eq₀] at hIci_lam hP_lam
  let f_lam : ℝ → ℝ := fun s ↦ U s * (2 * Real.sin (thetaOfTau s))
  have hf_lam_eq : (fun s ↦ Real.exp (∫ r in s..0, P r) *
      fderiv ℝ (fun p ↦ g p (thetaOfTau s) (Θ₀ s)) (E₀, lam₀) (0, 1)) = f_lam := by
    ext s
    rw [fderiv_thetaFieldRHS_param]
    simp [U, f_lam]
  rw [hf_lam_eq] at hIic_lam hM_lam hIci_lam hP_lam
  obtain ⟨hf_lam_int, hd_lam_val⟩ := integral_union_Iic_Ici hIic_lam hIci_lam hM_lam hP_lam
  rw [← hΦ_fderiv (0, 1)] at hd_lam_val
  obtain ⟨hIic_E, hM_E⟩ := hM_var (1, 0)
  obtain ⟨hIci_E, hP_E⟩ := hP_var (1, 0)
  rw [hy_eq₀] at hIci_E hP_E
  let f_E : ℝ → ℝ := fun s ↦ U s * (2 * a * Real.sin (thetaOfTau s) ^ 2 * Real.sin (Θ₀ s))
  have hf_E_eq : (fun s ↦ Real.exp (∫ r in s..0, P r) *
      fderiv ℝ (fun p ↦ g p (thetaOfTau s) (Θ₀ s)) (E₀, lam₀) (1, 0)) = f_E := by
    ext s
    rw [fderiv_thetaFieldRHS_param]
    simp [U, f_E]
  rw [hf_E_eq] at hIic_E hM_E hIci_E hP_E
  obtain ⟨hf_E_int, hd_E_val⟩ := integral_union_Iic_Ici hIic_E hIci_E hM_E hP_E
  rw [← hΦ_fderiv (1, 0)] at hd_E_val
  have hΘ₀_cont : Continuous Θ₀ :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hyMinus_deriv (E₀, lam₀) (mem_univ _) τ).continuousAt
  have hP_cont : Continuous P := by
    have heq : P = fun r ↦ thetaFieldRHS_derivTheta a E₀ κ (thetaOfTau r) (Θ₀ r) := by
      ext r
      exact deriv_thetaFieldRHS_theta_var a E₀ κ lam₀ (thetaOfTau r) (Θ₀ r)
    rw [heq]
    exact (continuous_thetaFieldRHS_derivTheta a E₀ κ).comp (hx_cont.prodMk hΘ₀_cont)
  have hU_cont : Continuous U := by
    have hint_eq : (fun s ↦ ∫ r in s..0, P r) = fun s ↦ -∫ r in (0 : ℝ)..s, P r :=
      funext fun s ↦ intervalIntegral.integral_symm 0 s
    have hcont_int : Continuous (fun s ↦ ∫ r in s..0, P r) := by
      rw [hint_eq]
      exact (continuous_iff_continuousAt.mpr fun s ↦
        (hP_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt).neg
    exact Real.continuous_exp.comp hcont_int
  have hU_pos : ∀ s : ℝ, 0 < U s := fun s ↦ Real.exp_pos _
  have hf_lam_cont : Continuous f_lam :=
    hU_cont.mul (continuous_const.mul (Real.continuous_sin.comp hx_cont))
  have hf_E_cont : Continuous f_E :=
    hU_cont.mul (((continuous_const.mul ((Real.continuous_sin.comp hx_cont).pow 2)).mul
      (Real.continuous_sin.comp hΘ₀_cont)))
  have h_sin_pos : ∀ s : ℝ, 0 < Real.sin (thetaOfTau s) := fun s ↦
    Real.sin_pos_of_pos_of_lt_pi (thetaOfTau_mem_Ioo s).1 (thetaOfTau_mem_Ioo s).2
  have hd_lam_pos : 0 < fderiv ℝ Φ (E₀, lam₀) (0, 1) := by
    rw [hd_lam_val]
    exact integral_pos_of_nonneg_of_pos_on_Icc hf_lam_int hf_lam_cont
      (fun s ↦ mul_nonneg (hU_pos s).le (mul_pos two_pos (h_sin_pos s)).le) zero_lt_one
      (fun s _ ↦ mul_pos (hU_pos s) (mul_pos two_pos (h_sin_pos s)))
  have huniq : ∀ E lam : ℝ, True → Φ (E, lam) = 0 → lam = thetaConnectorLam a E κ N := by
    intro E lam _ h0
    have hreg := thetaFlow_isCylinderReg a E κ
    have hx := thetaOfTau_isBaseFlow a E κ
    have hmem := mem_thetaFlow_I a E κ (-lam)
    have h_all : ∀ τ : ℝ, yMinus (E, lam) τ = yPlus (E, lam) τ :=
      eqOn_of_eq_at hreg hx hmem
        (fun τ ↦ by simpa [thetaFlow_g] using hyMinus_deriv (E, lam) (mem_univ _) τ)
        (fun τ ↦ by simpa [thetaFlow_g] using hyPlus_deriv (E, lam) (mem_univ _) τ)
        (sub_eq_zero.mp h0)
    have hconn_p : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam) N := fun τ ↦ by
      have hτ := h_all τ
      dsimp only [yMinus, yPlus] at hτ
      linarith
    exact thetaConnectorLam_unique hκ hconn_p
  obtain ⟨hcd, hderiv_eq⟩ := ift_deriv_of_contDiffAt hΦ_cd hΦ₀ hd_E_val hd_lam_val
    (by rw [← hd_lam_val]; exact hd_lam_pos.ne') isOpen_univ trivial huniq
  refine ⟨hcd, ?_⟩
  let g_dom : ℝ → ℝ := fun s ↦ U s * Real.sin (thetaOfTau s)
  let f_num : ℝ → ℝ := fun s ↦ U s * Real.sin (thetaOfTau s) ^ 2 * Real.sin (Θ₀ s)
  have hg_dom_eq : g_dom = fun s ↦ (1 / 2 : ℝ) * f_lam s := by
    ext s; dsimp [g_dom, f_lam]; ring
  have hf_num_eq : f_num = fun s ↦ (1 / (2 * a)) * f_E s := by
    ext s; dsimp [f_num, f_E]; field_simp [ha.ne']
  have hg_dom_int : Integrable g_dom := hg_dom_eq ▸ hf_lam_int.const_mul (1 / 2)
  have hf_num_int : Integrable f_num := hf_num_eq ▸ hf_E_int.const_mul (1 / (2 * a))
  have hg_dom_cont : Continuous g_dom :=
    hU_cont.mul (Real.continuous_sin.comp hx_cont)
  have hf_num_cont : Continuous f_num :=
    (hU_cont.mul ((Real.continuous_sin.comp hx_cont).pow 2)).mul (Real.continuous_sin.comp hΘ₀_cont)
  have hf_E_eq_int : fderiv ℝ Φ (E₀, lam₀) (1, 0) = (2 * a) * ∫ s : ℝ, f_num s := by
    rw [hd_E_val, ← integral_const_mul]
    congr 1; ext s; dsimp [f_E, f_num]; ring
  have hf_lam_eq_int : fderiv ℝ Φ (E₀, lam₀) (0, 1) = 2 * ∫ s : ℝ, g_dom s := by
    rw [hd_lam_val, ← integral_const_mul]
    congr 1; ext s; dsimp [f_lam, g_dom]; ring
  have hg_pos_int : 0 < ∫ s : ℝ, g_dom s := by
    have h1 : 0 < 2 * ∫ s : ℝ, g_dom s := by rwa [← hf_lam_eq_int]
    linarith
  have h_le : ∀ s : ℝ, |f_num s| ≤ g_dom s := fun s ↦ by
    dsimp only [f_num, g_dom]
    rw [abs_mul, abs_mul, abs_of_pos (hU_pos s), abs_of_nonneg (sq_nonneg _), sq, mul_assoc,
      mul_assoc]
    have hs1 : Real.sin (thetaOfTau s) * |Real.sin (Θ₀ s)| ≤ 1 := by
      calc
        Real.sin (thetaOfTau s) * |Real.sin (Θ₀ s)| ≤ Real.sin (thetaOfTau s) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (h_sin_pos s).le
        _ = Real.sin (thetaOfTau s) := mul_one _
        _ ≤ 1 := Real.sin_le_one _
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (h_sin_pos s).le hs1) (hU_pos s).le
  have h_lt : ∀ s ∈ Set.Icc (1 : ℝ) 2, |f_num s| < g_dom s := fun s hs ↦ by
    dsimp only [f_num, g_dom]
    rw [abs_mul, abs_mul, abs_of_pos (hU_pos s), abs_of_nonneg (sq_nonneg _), sq, mul_assoc,
      mul_assoc]
    have hexp_gt : 1 < Real.exp s := Real.one_lt_exp_iff.mpr (by linarith [hs.1])
    have hsin_lt : Real.sin (thetaOfTau s) < 1 := by
      rw [sin_thetaOfTau, div_lt_one (by positivity)]
      nlinarith
    have hs1 : Real.sin (thetaOfTau s) * |Real.sin (Θ₀ s)| < 1 := by
      calc
        Real.sin (thetaOfTau s) * |Real.sin (Θ₀ s)| ≤ Real.sin (thetaOfTau s) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (h_sin_pos s).le
        _ = Real.sin (thetaOfTau s) := mul_one _
        _ < 1 := hsin_lt
    exact mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_right (h_sin_pos s) hs1) (hU_pos s)
  have h_int_lt : |∫ s : ℝ, f_num s| < ∫ s : ℝ, g_dom s :=
    abs_integral_lt_of_norm_lt_on_Icc hf_num_int hg_dom_int hf_num_cont hg_dom_cont
      h_le (by norm_num : (1 : ℝ) < 2) h_lt
  rw [hderiv_eq, ← hd_E_val, ← hd_lam_val, hf_E_eq_int, hf_lam_eq_int, abs_div, abs_neg,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * a),
    abs_of_pos (by positivity : 0 < 2 * ∫ s : ℝ, g_dom s)]
  have hdiv_eq : 2 * a * |∫ s : ℝ, f_num s| / (2 * ∫ s : ℝ, g_dom s) =
      a * |∫ s : ℝ, f_num s| / ∫ s : ℝ, g_dom s := by
    field_simp
  rw [hdiv_eq, div_lt_iff₀ hg_pos_int]
  exact mul_lt_mul_of_pos_left h_int_lt ha

/-- Proposition 3.26 (`\label{lambda c1 prop}`): for any `a > 0`, `κ ≠ 0`, `N : ℤ`, and
`E₀ ∈ [0, 1]`, `E ↦ thetaConnectorLam a E κ N` is `C¹` at `E₀` (and `C¹` on `[0, 1]`) with
`|deriv (fun E ↦ thetaConnectorLam a E κ N) E₀| < a`. -/
theorem thetaConnectorLam_contDiffAt_deriv {a κ E₀ : ℝ} (ha : 0 < a) (hE₀ : E₀ ∈ Set.Icc (0 : ℝ) 1)
    (hκ : κ ≠ 0) (N : ℤ) :
    ContDiffAt ℝ 1 (fun E ↦ thetaConnectorLam a E κ N) E₀ ∧
      |deriv (fun E ↦ thetaConnectorLam a E κ N) E₀| < a :=
  thetaConnectorLam_contDiffAt_deriv_of_conn ha hκ
    (thetaConnectorLam_isSaddlesConnector ha hE₀ hκ N)

/-- `ContDiffOn ℝ 1` form of Proposition 3.26 on `[0, 1]`. -/
theorem thetaConnectorLam_contDiffOn {a κ : ℝ} (ha : 0 < a) (hκ : κ ≠ 0) (N : ℤ) :
    ContDiffOn ℝ 1 (fun E ↦ thetaConnectorLam a E κ N) (Set.Icc 0 1) := fun _ hE ↦
  (thetaConnectorLam_contDiffAt_deriv ha hE hκ N).1.contDiffWithinAt

/-! ### 3. `C¹` Regularity and Derivative Bound for `E_N(λ)` (Proposition 3.27) -/

private lemma contDiff_omega_g (a γ κ : ℝ) :
    ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ omegaFieldRHS a γ κ q.1.1 q.1.2 q.2.1 q.2.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ omegaFieldRHS a γ κ q.1.1 q.1.2 q.2.1 q.2.2) =
      fun q ↦ 2 * a * Real.sin q.2.1 * Real.cos q.2.2 +
        2 * q.1.1 * Real.cos q.2.1 * Real.sin q.2.2 +
        2 * γ * Real.sin q.2.1 * Real.cos q.2.1 +
        2 * κ * Real.cos q.2.1 ^ 2 - 2 * a * q.1.2 :=
    funext fun q ↦ omegaFieldRHS_def _ _ _ _ _ _ _
  rw [heq]
  have hlam : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hE : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hsξ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.sin q.2.1) :=
    Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)
  have hcξ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.cos q.2.1) :=
    Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)
  have hsΩ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.sin q.2.2) :=
    Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)
  have hcΩ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ Real.cos q.2.2) :=
    Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)
  exact (((((contDiff_const.mul hsξ).mul hcΩ).add
    (((contDiff_const.mul hlam).mul hcξ).mul hsΩ)).add
    ((contDiff_const.mul hsξ).mul hcξ)).add
    (contDiff_const.mul (hcξ.pow 2))).sub (contDiff_const.mul hE)

private lemma fderiv_omegaFieldRHS_param (a γ κ ξ Ω : ℝ) (p₀ dp : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ omegaFieldRHS a γ κ p.1 p.2 ξ Ω) p₀ dp =
      2 * Real.cos ξ * Real.sin Ω * dp.1 - 2 * a * dp.2 := by
  let c₀ : ℝ :=
    2 * a * Real.sin ξ * Real.cos Ω + 2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (2 * Real.cos ξ * Real.sin Ω) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-2 * a) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq : (fun p : ℝ × ℝ ↦ omegaFieldRHS a γ κ p.1 p.2 ξ Ω) = fun p ↦ c₀ + L p := by
    ext p
    rw [omegaFieldRHS_def]
    dsimp only [c₀, L]
    rw [clm_lin_prod_apply]
    ring
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ omegaFieldRHS a γ κ p.1 p.2 ξ Ω) L p₀ := by
    rw [heq]
    exact (hasFDerivAt_const c₀ p₀).add L.hasFDerivAt |>.congr_fderiv (by simp)
  rw [hd.fderiv, clm_lin_prod_apply]
  ring

private lemma deriv_omegaFieldRHS_y_eq (a γ κ lam E ξ Ω : ℝ) :
    deriv (omegaFieldRHS a γ κ lam E ξ) Ω =
      -2 * a * Real.sin ξ * Real.sin Ω + 2 * lam * Real.cos ξ * Real.cos Ω := by
  have h1 : HasDerivAt (fun w ↦ 2 * a * Real.sin ξ * Real.cos w)
      (2 * a * Real.sin ξ * (-Real.sin Ω)) Ω := (Real.hasDerivAt_cos Ω).const_mul _
  have h2 : HasDerivAt (fun w ↦ 2 * lam * Real.cos ξ * Real.sin w)
      (2 * lam * Real.cos ξ * Real.cos Ω) Ω := (Real.hasDerivAt_sin Ω).const_mul _
  have h3 : HasDerivAt (fun _ : ℝ ↦ 2 * γ * Real.sin ξ * Real.cos ξ +
      2 * κ * Real.cos ξ ^ 2 - 2 * a * E) 0 Ω := hasDerivAt_const Ω _
  have hd : HasDerivAt (omegaFieldRHS a γ κ lam E ξ)
      (-2 * a * Real.sin ξ * Real.sin Ω + 2 * lam * Real.cos ξ * Real.cos Ω) Ω :=
    (((h1.add h2).add h3).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply, omegaFieldRHS_def]; ring)).congr_deriv (by ring)
  exact hd.deriv

/-- General Proposition 3.27 (`\label{E c1 prop}`): at any `Ω`-saddles connector `(λ₀, E₀)` with
`0 < a`, `E₀ ∈ (0, 1)`, and `N : ℤ`, `λ ↦ omegaConnectorEnergy a γ κ λ N` is `C¹` at `λ₀` with
`|deriv (fun λ ↦ omegaConnectorEnergy a γ κ λ N) λ₀| < 1 / a`. -/
theorem omegaConnectorEnergy_contDiffAt_deriv {a γ κ lam₀ E₀ : ℝ} {N : ℤ}
    (ha : 0 < a) (hE₀ : E₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hconn : IsSaddlesConnector (omegaFlow a γ κ lam₀) xiOfTau sMinusOm sPlusOm E₀ N) :
    ContDiffAt ℝ 1 (fun lam ↦ omegaConnectorEnergy a γ κ lam N) lam₀ ∧
      |deriv (fun lam ↦ omegaConnectorEnergy a γ κ lam N) lam₀| < 1 / a := by
  let U_open : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U_open := isOpen_univ.prod isOpen_Ioo
  have hp₀_mem : (lam₀, E₀) ∈ U_open := ⟨mem_univ _, hE₀⟩
  let g : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p ξ Ω ↦ omegaFieldRHS a γ κ p.1 p.2 ξ Ω
  let yMinus : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦
    unstableSaddleOrbit (omegaFlow a γ κ p.1) xiOfTau sMinusOm p.2 τ
  let yPlus : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦
    stableSaddleOrbit (omegaFlow a γ κ p.1) xiOfTau sPlusOm p.2 τ - 2 * Real.pi * N
  let sMinus : (ℝ × ℝ) → ℝ := fun p ↦ sMinusOm p.2
  let sPlus : (ℝ × ℝ) → ℝ := fun p ↦ sPlusOm p.2 - 2 * Real.pi * N
  have hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) :=
    contDiff_omega_g a γ κ
  have hx_cont : Continuous xiOfTau :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_xiOfTau τ).continuousAt
  have harccos_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Real.arccos p.2) U_open :=
    Real.contDiffOn_arccos.comp contDiffOn_snd fun p hp ↦ by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h1 | h2) <;> linarith [hp.2.1, hp.2.2]
  have hsMinus_cd : ContDiffOn ℝ 1 sMinus U_open := by
    have heq : sMinus = fun p ↦ -Real.pi + Real.arccos p.2 := funext fun p ↦ sMinusOm_def p.2
    rw [heq]
    exact contDiffOn_const.add harccos_cd
  have hsPlus_cd : ContDiffOn ℝ 1 sPlus U_open := by
    have heq : sPlus = fun p ↦ -Real.arccos p.2 - 2 * Real.pi * N :=
      funext fun p ↦ congrArg (· - 2 * Real.pi * N) (sPlusOm_def p.2)
    rw [heq]
    exact harccos_cd.neg.sub contDiffOn_const
  have hg_zero_minus : ∀ p ∈ U_open, g p (-(Real.pi / 2)) (sMinus p) = 0 := fun p hp ↦ by
    have heq := (omegaFlow_hasCylinderEquilibria ha γ κ p.1).eq_left_iff p.2 hp.2
      (sMinusOm p.2) |>.mpr (Or.inr rfl)
    simpa [g, sMinus, omegaFlow_def] using heq
  have hg_zero_plus : ∀ p ∈ U_open, g p (Real.pi / 2) (sPlus p) = 0 := fun p hp ↦ by
    have hreg := omegaFlow_isCylinderReg a γ κ p.1
    have heq0 := (omegaFlow_hasCylinderEquilibria ha γ κ p.1).eq_right_iff p.2 hp.2
      (sPlusOm p.2) |>.mpr (Or.inl rfl)
    have hper := (hreg.g_periodic p.2 hp.2 (Real.pi / 2)).int_mul (-N) (sPlusOm p.2)
    have harg : sPlusOm p.2 + ((-N : ℤ) : ℝ) * (2 * Real.pi) = sPlus p := by
      dsimp [sPlus]; push_cast; ring
    rw [harg] at hper
    simpa [g, omegaFlow_def] using hper.trans heq0
  have hg_neg : deriv (g (lam₀, E₀) (-(Real.pi / 2))) (sMinus (lam₀, E₀)) < 0 := by
    have h := (omegaFlow_hasCylinderEquilibria ha γ κ lam₀).deriv_sMinus_neg E₀ hE₀
    simpa [g, sMinus, omegaFlow_def] using h
  have hg_pos : 0 < deriv (g (lam₀, E₀) (Real.pi / 2)) (sPlus (lam₀, E₀)) := by
    have hreg := omegaFlow_isCylinderReg a γ κ lam₀
    have h := (omegaFlow_hasCylinderEquilibria ha γ κ lam₀).deriv_sPlus_pos E₀ hE₀
    have hper := deriv_shift_periodic hreg hE₀ (Real.pi / 2) (sPlusOm E₀) (-N)
    have harg : sPlusOm E₀ + 2 * Real.pi * ((-N : ℤ) : ℝ) = sPlus (lam₀, E₀) := by
      dsimp [sPlus]; push_cast; ring
    rw [omegaFlow_def] at hper h
    dsimp only at hper h
    rw [← harg]
    change 0 < deriv (omegaFieldRHS a γ κ lam₀ E₀ (Real.pi / 2)) _
    rwa [hper]
  have hyMinus_deriv : ∀ p ∈ U_open, ∀ τ : ℝ,
      HasDerivAt (yMinus p) (g p (xiOfTau τ) (yMinus p τ)) τ := fun p hp τ ↦ by
    have hd := unstableSaddleOrbit_hasDerivAt (omegaFlow_isCylinderReg a γ κ p.1)
      (xiOfTau_isBaseFlow a γ κ p.1) (omegaFlow_hasCylinderEquilibria ha γ κ p.1) hp.2 τ
    simpa [yMinus, g, omegaFlow_def] using hd
  have hyMinus_bot : ∀ p ∈ U_open, Tendsto (yMinus p) atBot (𝓝 (sMinus p)) := fun p hp ↦
    unstableSaddleOrbit_tendsto (omegaFlow_isCylinderReg a γ κ p.1)
      (xiOfTau_isBaseFlow a γ κ p.1) (omegaFlow_hasCylinderEquilibria ha γ κ p.1) hp.2
  have hyPlus_deriv : ∀ p ∈ U_open, ∀ τ : ℝ,
      HasDerivAt (yPlus p) (g p (xiOfTau τ) (yPlus p τ)) τ := fun p hp τ ↦ by
    have hreg := omegaFlow_isCylinderReg a γ κ p.1
    have hd := (stableSaddleOrbit_hasDerivAt hreg (xiOfTau_isBaseFlow a γ κ p.1)
      (omegaFlow_hasCylinderEquilibria ha γ κ p.1) hp.2 τ).sub_const (2 * Real.pi * N)
    have hper := (hreg.g_periodic p.2 hp.2 (xiOfTau τ)).int_mul (-N)
      (stableSaddleOrbit (omegaFlow a γ κ p.1) xiOfTau sPlusOm p.2 τ)
    have harg : stableSaddleOrbit (omegaFlow a γ κ p.1) xiOfTau sPlusOm p.2 τ +
        ((-N : ℤ) : ℝ) * (2 * Real.pi) = yPlus p τ := by
      dsimp [yPlus]; push_cast; ring
    rw [harg] at hper
    change HasDerivAt (yPlus p) ((omegaFlow a γ κ p.1).g p.2 (xiOfTau τ)
      (stableSaddleOrbit (omegaFlow a γ κ p.1) xiOfTau sPlusOm p.2 τ)) τ at hd
    rw [← hper] at hd
    simpa [g, omegaFlow_def] using hd
  have hyPlus_top : ∀ p ∈ U_open, Tendsto (yPlus p) atTop (𝓝 (sPlus p)) := fun p hp ↦
    (stableSaddleOrbit_tendsto (omegaFlow_isCylinderReg a γ κ p.1)
      (xiOfTau_isBaseFlow a γ κ p.1) (omegaFlow_hasCylinderEquilibria ha γ κ p.1)
      hp.2).sub_const (2 * Real.pi * N)
  obtain ⟨hM_cd, hM_var⟩ := unstable_manifold_c1_variational hU_open hp₀_mem hg_smooth
    hx_cont tendsto_xiOfTau_atBot hsMinus_cd hg_zero_minus hg_neg hyMinus_deriv hyMinus_bot
  obtain ⟨hP_cd, hP_var⟩ := stable_manifold_c1_variational hU_open hp₀_mem hg_smooth
    hx_cont tendsto_xiOfTau_atTop hsPlus_cd hg_zero_plus hg_pos hyPlus_deriv hyPlus_top
  let Φ : ℝ × ℝ → ℝ := fun p ↦ yMinus p 0 - yPlus p 0
  have hΦ_cd : ContDiffAt ℝ 1 Φ (lam₀, E₀) := hM_cd.sub hP_cd
  have hΦ₀ : Φ (lam₀, E₀) = 0 := by
    dsimp only [Φ, yMinus, yPlus]
    linarith [hconn 0]
  have hy_eq₀ : yPlus (lam₀, E₀) = yMinus (lam₀, E₀) := by
    ext τ
    dsimp only [yMinus, yPlus]
    linarith [hconn τ]
  let Ω₀ : ℝ → ℝ := yMinus (lam₀, E₀)
  let P : ℝ → ℝ := fun r ↦ deriv (g (lam₀, E₀) (xiOfTau r)) (Ω₀ r)
  let U_var : ℝ → ℝ := fun s ↦ Real.exp (∫ r in s..0, P r)
  have hΦ_fderiv : ∀ dp : ℝ × ℝ,
      fderiv ℝ Φ (lam₀, E₀) dp =
        fderiv ℝ (fun p ↦ yMinus p 0) (lam₀, E₀) dp -
          fderiv ℝ (fun p ↦ yPlus p 0) (lam₀, E₀) dp := fun dp ↦ by
    have hd := (hM_cd.differentiableAt (by decide)).hasFDerivAt.sub
      (hP_cd.differentiableAt (by decide)).hasFDerivAt
    change fderiv ℝ ((fun p ↦ yMinus p 0) - fun p ↦ yPlus p 0) (lam₀, E₀) dp = _
    rw [hd.fderiv]
    rfl
  obtain ⟨hIic_E, hM_E⟩ := hM_var (0, 1)
  obtain ⟨hIci_E, hP_E⟩ := hP_var (0, 1)
  rw [hy_eq₀] at hIci_E hP_E
  let f_E : ℝ → ℝ := fun s ↦ U_var s * (-2 * a)
  have hf_E_eq : (fun s ↦ Real.exp (∫ r in s..0, P r) *
      fderiv ℝ (fun p ↦ g p (xiOfTau s) (Ω₀ s)) (lam₀, E₀) (0, 1)) = f_E := by
    ext s
    rw [fderiv_omegaFieldRHS_param]
    simp [U_var, f_E]
  rw [hf_E_eq] at hIic_E hM_E hIci_E hP_E
  obtain ⟨hf_E_int, hd_E_val⟩ := integral_union_Iic_Ici hIic_E hIci_E hM_E hP_E
  rw [← hΦ_fderiv (0, 1)] at hd_E_val
  obtain ⟨hIic_lam, hM_lam⟩ := hM_var (1, 0)
  obtain ⟨hIci_lam, hP_lam⟩ := hP_var (1, 0)
  rw [hy_eq₀] at hIci_lam hP_lam
  let f_lam : ℝ → ℝ := fun s ↦ U_var s * (2 * Real.cos (xiOfTau s) * Real.sin (Ω₀ s))
  have hf_lam_eq : (fun s ↦ Real.exp (∫ r in s..0, P r) *
      fderiv ℝ (fun p ↦ g p (xiOfTau s) (Ω₀ s)) (lam₀, E₀) (1, 0)) = f_lam := by
    ext s
    rw [fderiv_omegaFieldRHS_param]
    simp [U_var, f_lam]
  rw [hf_lam_eq] at hIic_lam hM_lam hIci_lam hP_lam
  obtain ⟨hf_lam_int, hd_lam_val⟩ := integral_union_Iic_Ici hIic_lam hIci_lam hM_lam hP_lam
  rw [← hΦ_fderiv (1, 0)] at hd_lam_val
  have hΩ₀_cont : Continuous Ω₀ :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hyMinus_deriv (lam₀, E₀) hp₀_mem τ).continuousAt
  have hP_cont : Continuous P := by
    have heq : P = fun r ↦ -2 * a * Real.sin (xiOfTau r) * Real.sin (Ω₀ r) +
        2 * lam₀ * Real.cos (xiOfTau r) * Real.cos (Ω₀ r) := by
      ext r
      exact deriv_omegaFieldRHS_y_eq a γ κ lam₀ E₀ (xiOfTau r) (Ω₀ r)
    rw [heq]
    fun_prop
  have hU_cont : Continuous U_var := by
    have hint_eq : (fun s ↦ ∫ r in s..0, P r) = fun s ↦ -∫ r in (0 : ℝ)..s, P r :=
      funext fun s ↦ intervalIntegral.integral_symm 0 s
    have hcont_int : Continuous (fun s ↦ ∫ r in s..0, P r) := by
      rw [hint_eq]
      exact (continuous_iff_continuousAt.mpr fun s ↦
        (hP_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt).neg
    exact Real.continuous_exp.comp hcont_int
  have hU_pos : ∀ s : ℝ, 0 < U_var s := fun s ↦ Real.exp_pos _
  have hU_int_eq : U_var = fun s ↦ (-1 / (2 * a)) * f_E s := by
    ext s; dsimp [f_E]; field_simp [ha.ne']
  have hU_int : Integrable U_var := hU_int_eq ▸ hf_E_int.const_mul (-1 / (2 * a))
  have hU_int_pos : 0 < ∫ s : ℝ, U_var s :=
    integral_pos_of_nonneg_of_pos_on_Icc hU_int hU_cont (fun s ↦ (hU_pos s).le) zero_lt_one
      (fun s _ ↦ hU_pos s)
  have hd_E_neg : fderiv ℝ Φ (lam₀, E₀) (0, 1) < 0 := by
    rw [hd_E_val, show (fun s ↦ U_var s * (-2 * a)) = fun s ↦ (-2 * a) * U_var s by
      ext s; ring, integral_const_mul]
    exact mul_neg_of_neg_of_pos (by linarith) hU_int_pos
  have huniq : ∀ lam E : ℝ, E ∈ Set.Ioo (0 : ℝ) 1 → Φ (lam, E) = 0 →
      E = omegaConnectorEnergy a γ κ lam N := by
    intro lam E hE h0
    have hreg := omegaFlow_isCylinderReg a γ κ lam
    have hx := xiOfTau_isBaseFlow a γ κ lam
    have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
    have h_all : ∀ τ : ℝ, yMinus (lam, E) τ = yPlus (lam, E) τ :=
      eqOn_of_eq_at hreg hx hE
        (fun τ ↦ by simpa [omegaFlow_def] using hyMinus_deriv (lam, E) ⟨mem_univ _, hE⟩ τ)
        (fun τ ↦ by simpa [omegaFlow_def] using hyPlus_deriv (lam, E) ⟨mem_univ _, hE⟩ τ)
        (sub_eq_zero.mp h0)
    have hconn_p : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N :=
      fun τ ↦ by
        have hτ := h_all τ
        dsimp only [yMinus, yPlus] at hτ
        linarith
    exact omegaConnectorEnergy_unique ha hE hconn_p
  obtain ⟨hcd, hderiv_eq⟩ := ift_deriv_of_contDiffAt hΦ_cd hΦ₀ hd_lam_val hd_E_val
    (by rw [← hd_E_val]; exact hd_E_neg.ne) isOpen_Ioo hE₀ huniq
  refine ⟨hcd, ?_⟩
  let f_num : ℝ → ℝ := fun s ↦ U_var s * Real.cos (xiOfTau s) * Real.sin (Ω₀ s)
  have hf_num_eq : f_num = fun s ↦ (1 / 2 : ℝ) * f_lam s := by
    ext s; dsimp [f_num, f_lam]; ring
  have hf_num_int : Integrable f_num := hf_num_eq ▸ hf_lam_int.const_mul (1 / 2)
  have hf_num_cont : Continuous f_num :=
    (hU_cont.mul (Real.continuous_cos.comp hx_cont)).mul (Real.continuous_sin.comp hΩ₀_cont)
  have h_le : ∀ s : ℝ, |f_num s| ≤ U_var s := fun s ↦ by
    dsimp only [f_num]
    rw [abs_mul, abs_mul, abs_of_pos (hU_pos s), mul_assoc]
    have h1 : |Real.cos (xiOfTau s)| * |Real.sin (Ω₀ s)| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Real.abs_cos_le_one _)
    exact mul_le_of_le_one_right (hU_pos s).le h1
  have h_lt : ∀ s ∈ Set.Icc (1 : ℝ) 2, |f_num s| < U_var s := fun s hs ↦ by
    dsimp only [f_num]
    rw [abs_mul, abs_mul, abs_of_pos (hU_pos s), mul_assoc]
    have hcos_lt : |Real.cos (xiOfTau s)| < 1 := by
      rw [xiOfTau_def, Real.cos_arctan, abs_div, abs_one, abs_of_pos (by positivity),
        div_lt_one (by positivity)]
      have hsq_gt : (1 : ℝ) ^ 2 < Real.sqrt (1 + s ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [hs.1]
      nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < 1 + s ^ 2)]
    have h1 : |Real.cos (xiOfTau s)| * |Real.sin (Ω₀ s)| < 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt hcos_lt
    exact mul_lt_of_lt_one_right (hU_pos s) h1
  have h_int_lt : |∫ s : ℝ, f_num s| < ∫ s : ℝ, U_var s :=
    abs_integral_lt_of_norm_lt_on_Icc hf_num_int hU_int hf_num_cont hU_cont
      h_le (by norm_num : (1 : ℝ) < 2) h_lt
  have hf_lam_int_eq : fderiv ℝ Φ (lam₀, E₀) (1, 0) = 2 * ∫ s : ℝ, f_num s := by
    rw [hd_lam_val, ← integral_const_mul]
    congr 1; ext s; dsimp [f_lam, f_num]; ring
  have hf_E_int_eq : fderiv ℝ Φ (lam₀, E₀) (0, 1) = (-2 * a) * ∫ s : ℝ, U_var s := by
    rw [hd_E_val, show (fun s ↦ U_var s * (-2 * a)) = fun s ↦ (-2 * a) * U_var s by
      ext s; ring, integral_const_mul]
  rw [hderiv_eq, ← hd_lam_val, ← hd_E_val, hf_lam_int_eq, hf_E_int_eq]
  have hdiv_eq : -(2 * ∫ s : ℝ, f_num s) / (-2 * a * ∫ s : ℝ, U_var s) =
      (∫ s : ℝ, f_num s) / (a * ∫ s : ℝ, U_var s) := by
    field_simp
  rw [hdiv_eq, abs_div, abs_of_pos (mul_pos ha hU_int_pos),
    div_lt_div_iff₀ (mul_pos ha hU_int_pos) ha]
  calc
    |∫ s : ℝ, f_num s| * a < (∫ s : ℝ, U_var s) * a := mul_lt_mul_of_pos_right h_int_lt ha
    _ = 1 * (a * ∫ s : ℝ, U_var s) := by ring

/-- Proposition 3.27 (`\label{E c1 prop}`, negative-`λ` regime): for all `N ≥ 0` and all
`λ` in `IsNegLamOmegaRegime a κ λ`, `λ ↦ omegaConnectorEnergy a γ κ λ N` is `C¹` at `λ` with
`|deriv (fun l ↦ omegaConnectorEnergy a γ κ l N) lam| < 1 / a`. -/
theorem omegaConnectorEnergy_neg_contDiffAt_deriv {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) {N : ℤ} (hN : 0 ≤ N) :
    ContDiffAt ℝ 1 (fun l ↦ omegaConnectorEnergy a γ κ l N) lam ∧
      |deriv (fun l ↦ omegaConnectorEnergy a γ κ l N) lam| < 1 / a :=
  omegaConnectorEnergy_contDiffAt_deriv ha
    (omegaConnectorEnergy_mem_Ioo_neg ha ha_max hγ_min hγ hκ hlam hN)
    (omegaConnectorEnergy_isSaddlesConnector_neg ha ha_max hγ_min hγ hκ hlam hN)

/-- `ContDiffOn ℝ 1` form of Proposition 3.27 on the admissible negative-`λ` regime (`N ≥ 0`). -/
theorem omegaConnectorEnergy_neg_contDiffOn {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) {N : ℤ} (hN : 0 ≤ N) :
    ContDiffOn ℝ 1 (fun l ↦ omegaConnectorEnergy a γ κ l N) {l | IsNegLamOmegaRegime a κ l} :=
  fun _ hl ↦
    (omegaConnectorEnergy_neg_contDiffAt_deriv ha ha_max hγ_min hγ hκ hl hN).1.contDiffWithinAt

/-- Proposition 3.27 (`\label{E c1 prop}`, positive-`λ` regime): for all `N ≥ 1` and all
`λ` in `IsPosLamOmegaRegime a κ λ`, `λ ↦ omegaConnectorEnergy a γ κ λ N` is `C¹` at `λ` with
`|deriv (fun l ↦ omegaConnectorEnergy a γ κ l N) lam| < 1 / a`. -/
theorem omegaConnectorEnergy_pos_contDiffAt_deriv {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) {N : ℤ} (hN : 1 ≤ N) :
    ContDiffAt ℝ 1 (fun l ↦ omegaConnectorEnergy a γ κ l N) lam ∧
      |deriv (fun l ↦ omegaConnectorEnergy a γ κ l N) lam| < 1 / a :=
  omegaConnectorEnergy_contDiffAt_deriv ha
    (omegaConnectorEnergy_mem_Ioo_pos ha ha_max hγ_min hγ hκ hlam hN)
    (omegaConnectorEnergy_isSaddlesConnector_pos ha ha_max hγ_min hγ hκ hlam hN)

/-- `ContDiffOn ℝ 1` form of Proposition 3.27 on the admissible positive-`λ` regime (`N ≥ 1`). -/
theorem omegaConnectorEnergy_pos_contDiffOn {a γ κ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) {N : ℤ} (hN : 1 ≤ N) :
    ContDiffOn ℝ 1 (fun l ↦ omegaConnectorEnergy a γ κ l N) {l | IsPosLamOmegaRegime a κ l} :=
  fun _ hl ↦
    (omegaConnectorEnergy_pos_contDiffAt_deriv ha ha_max hγ_min hγ hκ hl hN).1.contDiffWithinAt

end

end Papers.arxiv_2112_00073
