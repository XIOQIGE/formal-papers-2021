module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly A. Krasikov, Andrey V. Nesterov,
   "Computational aspects of finding a solution asymptotics for a singularly perturbed system of
   differential equations", arXiv:2110.05082, https://arxiv.org/abs/2110.05082. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05082.DispersionMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Hyperbolic-to-Parabolic Multiscale PDE Correspondence

Formalizes the singularly perturbed differential-equation asymptotics of Section 1 of Krasikov and
Nesterov (`arXiv:2110.05082v1`, `210111_CMMF_LLNCS_eng_preprint.tex`,
lines 75–113):

1. **Differential operators and coordinates**: the singularly perturbed hyperbolic operator
   `ε^2 (∂_t U + ∑_i D_i ∂_{x_i} U) - A U` ((1)), the splash initial data
   `ω(x / ε) H` ((2)), the moving self-similar coordinates `ζ_i = (x_i - v_i t) / ε`
   ((4)), and the limit parabolic differential operator
   `∂_t φ + ∑_{i,j} M_{ij} ∂_{ζ_i} ∂_{ζ_j} φ` ((5)).
2. **Two-term multiscale asymptotic matching**: construction of the two-term ansatz
   `φ₀(ζ, t) h₁ + ε ∑_j ∂_{ζ_j} φ₀(ζ, t) G (Ψ_j h₁)` extending (3) and proof of exact
   cancellation of the $O(1)$ and $O(\varepsilon)$ terms under the $h_1^*$ projection, yielding
   `ε^2` times `parabolicOperator` plus an explicit $O(\varepsilon^3)$ remainder via Schwarz
   symmetry of mixed second derivatives.

## Main declarations

 * `Papers.arxiv_2110_05082.hyperbolicOperator`, `Papers.arxiv_2110_05082.splashInitial`,
  `Papers.arxiv_2110_05082.movingCoord`, `Papers.arxiv_2110_05082.parabolicOperator`,
  `Papers.arxiv_2110_05082.twoTermAnsatz`,
  `Papers.arxiv_2110_05082.splashInitial_eq_movingCoord_zero`,
  `Papers.arxiv_2110_05082.hyperbolicOperator_twoTermAnsatz_eq`,
  `Papers.arxiv_2110_05082.dotProduct_hyperbolicOperator_twoTermAnsatz`,
  `Papers.arxiv_2110_05082.dotProduct_hyperbolicOperator_twoTermAnsatz_of_parabolic`.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex`
(`arXiv:2110.05082v1`):
* Section 1, (1)–(2) (lines 75–89):
  `Papers.arxiv_2110_05082.hyperbolicOperator`, `Papers.arxiv_2110_05082.splashInitial`,
  `Papers.arxiv_2110_05082.splashInitial_eq_movingCoord_zero`.
* Section 1, (3)–(5) (lines 96–112):
  `Papers.arxiv_2110_05082.movingCoord`, `Papers.arxiv_2110_05082.parabolicOperator`,
  `Papers.arxiv_2110_05082.twoTermAnsatz`,
  `Papers.arxiv_2110_05082.hyperbolicOperator_twoTermAnsatz_eq`,
  `Papers.arxiv_2110_05082.dotProduct_hyperbolicOperator_twoTermAnsatz`,
  `Papers.arxiv_2110_05082.dotProduct_hyperbolicOperator_twoTermAnsatz_of_parabolic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05082

open Matrix

/-! ### 1. Differential operators, splash initial data, and moving coordinates -/

section ProfilesAndCoords

variable {ν κ : Type*}

/-- Splash initial profile `ω(x / ε) H` ((2) of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splashInitial (ω : (κ → ℝ) → ℝ) (H : ν → ℝ) (ε : ℝ) (x : κ → ℝ) :
    ν → ℝ :=
  ω (ε⁻¹ • x) • H

theorem splashInitial_def (ω : (κ → ℝ) → ℝ) (H : ν → ℝ) (ε : ℝ) (x : κ → ℝ) :
    splashInitial ω H ε x = ω (ε⁻¹ • x) • H := rfl

@[simp, grind =]
theorem splashInitial_apply (ω : (κ → ℝ) → ℝ) (H : ν → ℝ) (ε : ℝ) (x : κ → ℝ) (r : ν) :
    splashInitial ω H ε x r = ω (ε⁻¹ • x) * H r := rfl

/-- Moving self-similar coordinates `ζ_i = (x_i - v_i t) / ε` ((4) of
`arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def movingCoord (v : κ → ℝ) (ε : ℝ) (x : κ → ℝ) (t : ℝ) : κ → ℝ :=
  ε⁻¹ • (x - t • v)

theorem movingCoord_def (v : κ → ℝ) (ε : ℝ) (x : κ → ℝ) (t : ℝ) :
    movingCoord v ε x t = ε⁻¹ • (x - t • v) := rfl

@[simp, grind =]
theorem movingCoord_apply (v : κ → ℝ) (ε : ℝ) (x : κ → ℝ) (t : ℝ) (i : κ) :
    movingCoord v ε x t i = (x i - v i * t) / ε := by
  simp only [movingCoord_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
  ring

@[simp, grind =]
theorem movingCoord_zero_time (v : κ → ℝ) (ε : ℝ) (x : κ → ℝ) :
    movingCoord v ε x 0 = ε⁻¹ • x := by
  simp [movingCoord_def]

/-- At initial time `t = 0`, the splash initial datum (2) evaluates `ω` directly in the
moving self-similar coordinate `ζ = movingCoord v ε x 0 = x / ε`. -/
theorem splashInitial_eq_movingCoord_zero (ω : (κ → ℝ) → ℝ) (H : ν → ℝ) (v : κ → ℝ) (ε : ℝ)
    (x : κ → ℝ) :
    splashInitial ω H ε x = ω (movingCoord v ε x 0) • H := by
  rw [movingCoord_zero_time, splashInitial_def]

/-- Projection of the splash initial condition (2) against `h₁*`. -/
theorem dotProduct_splashInitial [Fintype ν] (ω : (κ → ℝ) → ℝ) (H h₁s : ν → ℝ) (v : κ → ℝ)
    (ε : ℝ) (x : κ → ℝ) :
    splashInitial ω H ε x ⬝ᵥ h₁s = ω (movingCoord v ε x 0) * (H ⬝ᵥ h₁s) := by
  rw [splashInitial_eq_movingCoord_zero, smul_dotProduct, smul_eq_mul]

/-- Smoothness of the splash initial condition `x ↦ ω(x / ε) H` ((2)) for smooth `ω`. -/
theorem contDiff_splashInitial [Fintype ν] [Fintype κ] {ω : (κ → ℝ) → ℝ}
    (hω : ContDiff ℝ (⊤ : WithTop ENat) ω) (H : ν → ℝ) (ε : ℝ) :
    ContDiff ℝ (⊤ : WithTop ENat) (splashInitial ω H ε) := by
  have hscale : ContDiff ℝ (⊤ : WithTop ENat) (fun x : κ → ℝ ↦ ε⁻¹ • x) :=
    contDiff_id.const_smul ε⁻¹
  exact (hω.comp hscale).smul contDiff_const

end ProfilesAndCoords

section Operators

variable {ν κ : Type*} [Fintype ν] [Fintype κ] [DecidableEq κ]

/-- Singularly perturbed hyperbolic differential operator
`ε^2 (∂_t U + ∑_i D_i ∂_{x_i} U) - A U` ((1) of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hyperbolicOperator (D : κ → Matrix ν ν ℝ) (A : Matrix ν ν ℝ) (ε : ℝ)
    (U : (κ → ℝ) → ℝ → (ν → ℝ)) (x : κ → ℝ) (t : ℝ) : ν → ℝ :=
  ε ^ 2 • (deriv (fun s ↦ U x s) t +
    ∑ i : κ, D i *ᵥ fderiv ℝ (fun y ↦ U y t) x (Pi.single i 1)) - A *ᵥ U x t

theorem hyperbolicOperator_def (D : κ → Matrix ν ν ℝ) (A : Matrix ν ν ℝ) (ε : ℝ)
    (U : (κ → ℝ) → ℝ → (ν → ℝ)) (x : κ → ℝ) (t : ℝ) :
    hyperbolicOperator D A ε U x t =
      ε ^ 2 • (deriv (fun s ↦ U x s) t +
        ∑ i : κ, D i *ᵥ fderiv ℝ (fun y ↦ U y t) x (Pi.single i 1)) - A *ᵥ U x t := rfl

omit [Fintype ν] in
/-- Limit parabolic differential operator
`∂_t φ + ∑_{i,j} M_{ij} ∂_{ζ_i} ∂_{ζ_j} φ` ((5) of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def parabolicOperator (M : Matrix κ κ ℝ) (φ : (κ → ℝ) → ℝ → ℝ)
    (ζ : κ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ φ ζ s) t +
    ∑ i : κ, ∑ j : κ, M i j *
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ z t) w (Pi.single j 1)) ζ (Pi.single i 1)

omit [Fintype ν] in
theorem parabolicOperator_def (M : Matrix κ κ ℝ) (φ : (κ → ℝ) → ℝ → ℝ) (ζ : κ → ℝ) (t : ℝ) :
    parabolicOperator M φ ζ t = deriv (fun s ↦ φ ζ s) t +
      ∑ i : κ, ∑ j : κ, M i j *
        fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ z t) w (Pi.single j 1)) ζ (Pi.single i 1) := rfl

/-- Two-term multiscale asymptotic ansatz
`φ₀(ζ, t) h₁ + ε ∑_j ∂_{ζ_j} φ₀(ζ, t) G (Ψ_j h₁)` extending (3) of
`arXiv:2110.05082v1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoTermAnsatz [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) (ε : ℝ) (φ₀ : (κ → ℝ) → ℝ → ℝ) (x : κ → ℝ) (t : ℝ) : ν → ℝ :=
  let v := driftVelocity D h₁ h₁s
  let ζ := movingCoord v ε x t
  φ₀ ζ t • h₁ +
    ε • ∑ j : κ, fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single j 1) •
      (G *ᵥ (shiftedTransportMatrix D h₁ h₁s j *ᵥ h₁))

theorem twoTermAnsatz_def [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) (ε : ℝ) (φ₀ : (κ → ℝ) → ℝ → ℝ) (x : κ → ℝ) (t : ℝ) :
    twoTermAnsatz D G h₁ h₁s ε φ₀ x t =
      let v := driftVelocity D h₁ h₁s
      let ζ := movingCoord v ε x t
      φ₀ ζ t • h₁ +
        ε • ∑ j : κ, fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single j 1) •
          (G *ᵥ (shiftedTransportMatrix D h₁ h₁s j *ᵥ h₁)) := rfl

end Operators

/-! ### 2. Exact two-term hyperbolic-to-parabolic asymptotic matching -/

section AsymptoticMatching

private lemma hasFDerivAt_movingCoord_space {κ : Type*} [Finite κ]
    (v : κ → ℝ) (ε : ℝ) (x : κ → ℝ) (t : ℝ) :
    HasFDerivAt (fun y ↦ movingCoord v ε y t)
      (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)) x := by
  let _ := Fintype.ofFinite κ
  have h : HasFDerivAt (fun y ↦ ε⁻¹ • (y - t • v))
      (ε⁻¹ • (ContinuousLinearMap.id ℝ (κ → ℝ) - 0)) x :=
    (((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) (t • v) x)).const_smul ε⁻¹)
  simpa only [movingCoord_def, sub_zero] using h

private lemma hasDerivAt_movingCoord_time {κ : Type*} [Finite κ]
    (v : κ → ℝ) (ε : ℝ) (x : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ movingCoord v ε x s) (-(ε⁻¹ • v)) t := by
  let _ := Fintype.ofFinite κ
  have h : HasDerivAt (fun s ↦ ε⁻¹ • (x - s • v)) (ε⁻¹ • (0 - (1 : ℝ) • v)) t :=
    (((hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const v)).const_smul ε⁻¹)
  simpa only [movingCoord_def, zero_sub, one_smul, smul_neg] using h

private lemma sum_single_smul_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ℝ) :
    (∑ i : κ, w i • (Pi.single i (1 : ℝ) : κ → ℝ)) = w := by
  ext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private lemma fderiv_comp_inl_eq {κ : Type*} [Finite κ] {φ₀ : (κ → ℝ) → ℝ → ℝ}
    {ζ : κ → ℝ} {t : ℝ} (hdiff : DifferentiableAt ℝ (Function.uncurry φ₀) (ζ, t)) :
    fderiv ℝ (fun z ↦ φ₀ z t) ζ =
      (fderiv ℝ (Function.uncurry φ₀) (ζ, t)).comp (ContinuousLinearMap.inl ℝ (κ → ℝ) ℝ) := by
  let _ := Fintype.ofFinite κ
  have hinl : HasFDerivAt (fun z : κ → ℝ ↦ (z, t)) (ContinuousLinearMap.inl ℝ (κ → ℝ) ℝ) ζ :=
    (hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk (hasFDerivAt_const (𝕜 := ℝ) t ζ)
  exact (hdiff.hasFDerivAt.comp ζ hinl).fderiv

private lemma deriv_time_eq_fderiv_inr {κ : Type*} [Finite κ] {φ₀ : (κ → ℝ) → ℝ → ℝ}
    {ζ : κ → ℝ} {t : ℝ} (hdiff : DifferentiableAt ℝ (Function.uncurry φ₀) (ζ, t)) :
    deriv (fun s ↦ φ₀ ζ s) t =
      fderiv ℝ (Function.uncurry φ₀) (ζ, t) (0, 1) := by
  let _ := Fintype.ofFinite κ
  have hinr : HasDerivAt (fun s : ℝ ↦ (ζ, s)) ((0 : κ → ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t ζ).prodMk (hasDerivAt_id t)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hinr).deriv

private lemma fderiv_partial_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {φ₀ : (κ → ℝ) → ℝ → ℝ} {ζ : κ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ₀) (ζ, t)) (i j : κ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single i 1)) ζ (Pi.single j 1) := by
  have hz : ContDiffAt ℝ 2 (fun z ↦ φ₀ z t) ζ := by
    have hinl : ContDiffAt ℝ 2 (fun z : κ → ℝ ↦ (z, t)) ζ :=
      (contDiff_id.contDiffAt).prodMk (contDiff_const.contDiffAt)
    exact hφ.comp ζ hinl
  have hsymm : IsSymmSndFDerivAt ℝ (fun z ↦ φ₀ z t) ζ := hz.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ φ₀ z t)) ζ :=
    (hz.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h1 : HasFDerivAt (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ z t)) ζ)) ζ :=
    HasFDerivAt.comp (f := fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w) ζ
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt) hd.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ z t)) ζ)) ζ :=
    HasFDerivAt.comp (f := fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w) ζ
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt) hd.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

/-- **Full-vector multiscale residual ((1), (3), (4))**: for any $C^2$
profile `φ₀` and `ε ≠ 0`, both the $O(1)$ and $O(\varepsilon)$ vector terms of `hyperbolicOperator`
applied to `twoTermAnsatz` vanish identically in `ν → ℝ`, leaving an exact `O(ε^2)` vector term
plus an explicit `O(ε^3)` time-variation vector remainder. -/
theorem hyperbolicOperator_twoTermAnsatz_eq {ν κ : Type*} [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {D : κ → Matrix ν ν ℝ} {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {ε : ℝ} (hε : ε ≠ 0) {φ₀ : (κ → ℝ) → ℝ → ℝ} {x : κ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ₀)
      (movingCoord (driftVelocity D h₁ h₁s) ε x t, t)) :
    let v := driftVelocity D h₁ h₁s
    let ζ := movingCoord v ε x t
    let Ψ := shiftedTransportMatrix D h₁ h₁s
    hyperbolicOperator D A ε (twoTermAnsatz D G h₁ h₁s ε φ₀) x t =
      ε ^ 2 • (deriv (fun s ↦ φ₀ ζ s) t • h₁ +
        ∑ i : κ, ∑ j : κ,
          fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) •
            ((Ψ i * G * Ψ j) *ᵥ h₁)) +
      ε ^ 3 • ∑ j : κ, deriv (fun s ↦ fderiv ℝ (fun w ↦ φ₀ w s) ζ (Pi.single j 1)) t •
        (G *ᵥ (Ψ j *ᵥ h₁)) := by
  intro v ζ Ψ
  let φ_fn : (κ → ℝ) × ℝ → ℝ := Function.uncurry φ₀
  have hφ_diff : DifferentiableAt ℝ φ_fn (ζ, t) := hφ.differentiableAt (by simp)
  have hDf_diff : DifferentiableAt ℝ (fderiv ℝ φ_fn) (ζ, t) :=
    (hφ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  let inlCLM := ContinuousLinearMap.inl ℝ (κ → ℝ) ℝ
  let gPart : κ → (κ → ℝ) × ℝ → ℝ := fun j p ↦ fderiv ℝ φ_fn p (inlCLM (Pi.single j 1))
  have hg_eq : ∀ (j : κ) (w : κ → ℝ) (s : ℝ),
      DifferentiableAt ℝ φ_fn (w, s) →
        fderiv ℝ (fun z ↦ φ₀ z s) w (Pi.single j 1) = gPart j (w, s) := fun j w s hdw ↦ by
    rw [fderiv_comp_inl_eq hdw]
    rfl
  have hg_diff : ∀ j : κ, DifferentiableAt ℝ (gPart j) (ζ, t) := fun j ↦
    (((ContinuousLinearMap.apply ℝ ℝ (inlCLM (Pi.single j 1))).hasFDerivAt).comp (ζ, t)
      hDf_diff.hasFDerivAt).differentiableAt
  have hnear : ∀ᶠ p : (κ → ℝ) × ℝ in nhds (ζ, t), DifferentiableAt ℝ φ_fn p :=
    ((hφ.of_le (by simp)).eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hspace_near : ∀ᶠ y in nhds x, DifferentiableAt ℝ φ_fn (movingCoord v ε y t, t) := by
    have hcont : ContinuousAt (fun y ↦ (movingCoord v ε y t, t)) x :=
      (hasFDerivAt_movingCoord_space v ε x t).continuousAt.prodMk continuousAt_const
    exact hcont.eventually hnear
  have htime_near : ∀ᶠ s in nhds t, DifferentiableAt ℝ φ_fn (movingCoord v ε x s, s) := by
    have hcont : ContinuousAt (fun s ↦ (movingCoord v ε x s, s)) t :=
      (hasDerivAt_movingCoord_time v ε x t).continuousAt.prodMk continuousAt_id
    exact hcont.eventually hnear
  have htime_const_near : ∀ᶠ s in nhds t, DifferentiableAt ℝ φ_fn (ζ, s) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (ζ, s)) t := continuousAt_const.prodMk continuousAt_id
    exact hcont.eventually hnear
  have hU_space : HasFDerivAt (fun y ↦ twoTermAnsatz D G h₁ h₁s ε φ₀ y t)
      (((fderiv ℝ φ_fn (ζ, t)).comp
          (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight h₁ +
        ε • ∑ j : κ, ((fderiv ℝ (gPart j) (ζ, t)).comp
          (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight
          (G *ᵥ (Ψ j *ᵥ h₁))) x := by
    have h1 : HasFDerivAt (fun y ↦ φ₀ (movingCoord v ε y t) t • h₁)
        (((fderiv ℝ φ_fn (ζ, t)).comp
          (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight h₁) x := by
      have hc : HasFDerivAt (fun y ↦ φ₀ (movingCoord v ε y t) t)
          ((fderiv ℝ φ_fn (ζ, t)).comp
            (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))) x := by
        have hp : HasFDerivAt (fun y ↦ (movingCoord v ε y t, t))
            (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ))) x :=
          (hasFDerivAt_movingCoord_space v ε x t).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
        exact hφ_diff.hasFDerivAt.comp x hp
      exact hc.smul_const h₁
    have h2 : HasFDerivAt (fun y ↦ ∑ j : κ, fderiv ℝ (fun z ↦ φ₀ z t) (movingCoord v ε y t)
          (Pi.single j 1) • (G *ᵥ (Ψ j *ᵥ h₁)))
        (∑ j : κ, ((fderiv ℝ (gPart j) (ζ, t)).comp
          (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight
          (G *ᵥ (Ψ j *ᵥ h₁))) x := by
      have hterm : ∀ j : κ, HasFDerivAt
          (fun y ↦ fderiv ℝ (fun z ↦ φ₀ z t) (movingCoord v ε y t) (Pi.single j 1) •
            (G *ᵥ (Ψ j *ᵥ h₁)))
          (((fderiv ℝ (gPart j) (ζ, t)).comp
            (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight
            (G *ᵥ (Ψ j *ᵥ h₁))) x := by
        intro j
        have hc_g : HasFDerivAt (fun y ↦ gPart j (movingCoord v ε y t, t))
            ((fderiv ℝ (gPart j) (ζ, t)).comp
              (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))) x := by
          have hp : HasFDerivAt (fun y ↦ (movingCoord v ε y t, t))
              (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ))) x :=
            (hasFDerivAt_movingCoord_space v ε x t).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
          exact (hg_diff j).hasFDerivAt.comp x hp
        have heq : (fun y ↦ fderiv ℝ (fun z ↦ φ₀ z t) (movingCoord v ε y t) (Pi.single j 1))
            =ᶠ[nhds x] (fun y ↦ gPart j (movingCoord v ε y t, t)) :=
          hspace_near.mono fun y hy ↦ hg_eq j (movingCoord v ε y t) t hy
        exact (hc_g.congr_of_eventuallyEq heq).smul_const (G *ᵥ (Ψ j *ᵥ h₁))
      exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
    simpa only [twoTermAnsatz_def, v, ζ, Ψ] using h1.fun_add (h2.fun_const_smul ε)
  have hU_time : HasDerivAt (fun s ↦ twoTermAnsatz D G h₁ h₁s ε φ₀ x s)
      ((fderiv ℝ φ_fn (ζ, t) (-(ε⁻¹ • v), 1)) • h₁ +
        ε • ∑ j : κ, (fderiv ℝ (gPart j) (ζ, t) (-(ε⁻¹ • v), 1)) •
          (G *ᵥ (Ψ j *ᵥ h₁))) t := by
    have h1 : HasDerivAt (fun s ↦ φ₀ (movingCoord v ε x s) s • h₁)
        ((fderiv ℝ φ_fn (ζ, t) (-(ε⁻¹ • v), 1)) • h₁) t := by
      have hp : HasDerivAt (fun s ↦ (movingCoord v ε x s, s)) (-(ε⁻¹ • v), (1 : ℝ)) t :=
        (hasDerivAt_movingCoord_time v ε x t).prodMk (hasDerivAt_id t)
      exact (hφ_diff.hasFDerivAt.comp_hasDerivAt
        (f := fun s ↦ (movingCoord v ε x s, s)) t hp).smul_const h₁
    have h2 : HasDerivAt (fun s ↦ ∑ j : κ, fderiv ℝ (fun z ↦ φ₀ z s) (movingCoord v ε x s)
          (Pi.single j 1) • (G *ᵥ (Ψ j *ᵥ h₁)))
        (∑ j : κ, (fderiv ℝ (gPart j) (ζ, t) (-(ε⁻¹ • v), 1)) •
          (G *ᵥ (Ψ j *ᵥ h₁))) t := by
      have hterm : ∀ j : κ, HasDerivAt
          (fun s ↦ fderiv ℝ (fun z ↦ φ₀ z s) (movingCoord v ε x s) (Pi.single j 1) •
            (G *ᵥ (Ψ j *ᵥ h₁)))
          ((fderiv ℝ (gPart j) (ζ, t) (-(ε⁻¹ • v), 1)) • (G *ᵥ (Ψ j *ᵥ h₁))) t := by
        intro j
        have hp : HasDerivAt (fun s ↦ (movingCoord v ε x s, s)) (-(ε⁻¹ • v), (1 : ℝ)) t :=
          (hasDerivAt_movingCoord_time v ε x t).prodMk (hasDerivAt_id t)
        have hc_g := (hg_diff j).hasFDerivAt.comp_hasDerivAt
          (f := fun s ↦ (movingCoord v ε x s, s)) t hp
        have heq : (fun s ↦ fderiv ℝ (fun z ↦ φ₀ z s) (movingCoord v ε x s) (Pi.single j 1))
            =ᶠ[nhds t] (fun s ↦ gPart j (movingCoord v ε x s, s)) :=
          htime_near.mono fun s hs ↦ hg_eq j (movingCoord v ε x s) s hs
        exact (hc_g.congr_of_eventuallyEq heq).smul_const (G *ᵥ (Ψ j *ᵥ h₁))
      exact HasDerivAt.fun_sum fun j _ ↦ hterm j
    simpa only [twoTermAnsatz_def, v, ζ, Ψ] using h1.fun_add (HasDerivAt.fun_const_smul ε h2)
  have hg_space : ∀ i j : κ,
      fderiv ℝ (gPart j) (ζ, t) (inlCLM (Pi.single i 1)) =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) := by
    intro i j
    have heq : (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1))
        =ᶠ[nhds ζ] (fun w ↦ gPart j (w, t)) := by
      have hcont : ContinuousAt (fun w : κ → ℝ ↦ (w, t)) ζ :=
        continuousAt_id.prodMk continuousAt_const
      exact (hcont.eventually hnear).mono fun w hw ↦ hg_eq j w t hw
    have hp : HasFDerivAt (fun w : κ → ℝ ↦ (w, t)) inlCLM ζ :=
      (hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk (hasFDerivAt_const (𝕜 := ℝ) t ζ)
    have hd1 : HasFDerivAt (fun w ↦ gPart j (w, t))
        ((fderiv ℝ (gPart j) (ζ, t)).comp inlCLM) ζ :=
      HasFDerivAt.comp (f := fun w : κ → ℝ ↦ (w, t)) ζ (hg_diff j).hasFDerivAt hp
    rw [(hd1.congr_of_eventuallyEq heq).fderiv]
    rfl
  have hg_time : ∀ j : κ,
      fderiv ℝ (gPart j) (ζ, t) (0, 1) =
        deriv (fun s ↦ fderiv ℝ (fun w ↦ φ₀ w s) ζ (Pi.single j 1)) t := by
    intro j
    have heq : (fun s ↦ fderiv ℝ (fun w ↦ φ₀ w s) ζ (Pi.single j 1))
        =ᶠ[nhds t] (fun s ↦ gPart j (ζ, s)) :=
      htime_const_near.mono fun s hs ↦ hg_eq j ζ s hs
    have hp : HasDerivAt (fun s : ℝ ↦ (ζ, s)) ((0 : κ → ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t ζ).prodMk (hasDerivAt_id t)
    have hd1 : HasDerivAt (fun s ↦ gPart j (ζ, s)) (fderiv ℝ (gPart j) (ζ, t) (0, 1)) t :=
      (hg_diff j).hasFDerivAt.comp_hasDerivAt t hp
    exact (hd1.congr_of_eventuallyEq heq).deriv.symm
  have hφ_x : ∀ i : κ, fderiv ℝ φ_fn (ζ, t) (inlCLM (Pi.single i 1)) =
      fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) := fun i ↦ by
    rw [fderiv_comp_inl_eq hφ_diff]; rfl
  have hφ_v : fderiv ℝ φ_fn (ζ, t) (-(ε⁻¹ • v), 1) =
      deriv (fun s ↦ φ₀ ζ s) t -
        ε⁻¹ * ∑ i : κ, v i * fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) := by
    have hsplit : (-(ε⁻¹ • v), (1 : ℝ)) =
        ((0 : κ → ℝ), (1 : ℝ)) - ε⁻¹ • inlCLM v := by
      ext <;> simp [inlCLM]
    rw [hsplit, map_sub, map_smul, smul_eq_mul, ← deriv_time_eq_fderiv_inr hφ_diff]
    have hlin : fderiv ℝ φ_fn (ζ, t) (inlCLM v) =
        ∑ i : κ, v i * fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) := by
      conv_lhs => rw [← sum_single_smul_eq v]
      simp only [map_sum, map_smul, smul_eq_mul, hφ_x]
    rw [hlin]
  have hg_v : ∀ j : κ, fderiv ℝ (gPart j) (ζ, t) (-(ε⁻¹ • v), 1) =
      deriv (fun s ↦ fderiv ℝ (fun w ↦ φ₀ w s) ζ (Pi.single j 1)) t -
        ε⁻¹ * ∑ i : κ, v i *
          fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) := by
    intro j
    have hsplit : (-(ε⁻¹ • v), (1 : ℝ)) =
        ((0 : κ → ℝ), (1 : ℝ)) - ε⁻¹ • inlCLM v := by
      ext <;> simp [inlCLM]
    rw [hsplit, map_sub, map_smul, smul_eq_mul, hg_time j]
    have hlin : fderiv ℝ (gPart j) (ζ, t) (inlCLM v) =
        ∑ i : κ, v i *
          fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) := by
      conv_lhs => rw [← sum_single_smul_eq v]
      simp only [map_sum, map_smul, smul_eq_mul, hg_space]
    rw [hlin]
  have hAU : A *ᵥ twoTermAnsatz D G h₁ h₁s ε φ₀ x t =
      ε • ∑ j : κ, fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single j 1) • (Ψ j *ᵥ h₁) := by
    rw [twoTermAnsatz_def, Matrix.mulVec_add, Matrix.mulVec_smul, hpair.mulVec_right, smul_zero,
      zero_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 2
    ext j
    rw [Matrix.mulVec_smul]
    have hj_orth : (Ψ j *ᵥ h₁) ⬝ᵥ h₁s = 0 :=
      shiftedTransportMatrix_mulVec_dotProduct D hpair.dotProduct_eq_one j
    rw [show shiftedTransportMatrix D h₁ h₁s j = Ψ j from rfl, hG.mulVec_eq hj_orth]
  rw [hyperbolicOperator_def, hU_time.deriv, hU_space.fderiv, hAU]
  have hspace_eval : ∀ i : κ,
      D i *ᵥ (((fderiv ℝ φ_fn (ζ, t)).comp
          (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight h₁ +
        ε • ∑ j : κ, ((fderiv ℝ (gPart j) (ζ, t)).comp
          (inlCLM.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)))).smulRight
          (G *ᵥ (Ψ j *ᵥ h₁))) (Pi.single i 1) =
      (ε⁻¹ * fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1)) • (D i *ᵥ h₁) +
      ∑ j : κ, fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) •
        (D i *ᵥ (G *ᵥ (Ψ j *ᵥ h₁))) := by
    intro i
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, hφ_x, hg_space]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  simp_rw [hspace_eval, hφ_v, hg_v]
  ext r
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Ψ, shiftedTransportMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec]
  simp only [show ∀ i, driftVelocity D h₁ h₁s i = v i from fun _ ↦ rfl]
  simp only [sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_assoc]
  have hε0 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε
  have hε1 : ε ^ 2 * ε⁻¹ = ε := by
    rw [sq, mul_assoc, hε0, mul_one]
  have hswap1 : ∑ j : κ, ∑ i : κ,
        ε ^ 2 * (ε * (ε⁻¹ * (v i *
          (fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) *
            (G *ᵥ (D j *ᵥ h₁ - v j • h₁)) r)))) =
      ∑ i : κ, ∑ j : κ,
        ε ^ 2 * (fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) *
          (v i * (G *ᵥ (D j *ᵥ h₁ - v j • h₁)) r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc ε ^ 2 * (ε * (ε⁻¹ * (v i *
          (fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) *
            (G *ᵥ (D j *ᵥ h₁ - v j • h₁)) r))))
        = (ε * ε⁻¹) * (ε ^ 2 *
          (fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) *
            (v i * (G *ᵥ (D j *ᵥ h₁ - v j • h₁)) r))) := by ring
      _ = ε ^ 2 *
          (fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) *
            (v i * (G *ᵥ (D j *ᵥ h₁ - v j • h₁)) r)) := by rw [hε0, one_mul]
  have hε_lin : ∀ i : κ,
      ε ^ 2 * (ε⁻¹ * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * (D i *ᵥ h₁) r)) =
        ε * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * (D i *ᵥ h₁) r) := fun i ↦ by
    rw [← mul_assoc, hε1]
  have hε_v : ∀ i : κ,
      ε ^ 2 * (ε⁻¹ * (v i * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * h₁ r))) =
        ε * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * (v i * h₁ r)) := fun i ↦ by
    calc ε ^ 2 * (ε⁻¹ * (v i * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * h₁ r)))
        = (ε ^ 2 * ε⁻¹) * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * (v i * h₁ r)) := by ring
      _ = ε * (fderiv ℝ (fun z ↦ φ₀ z t) ζ (Pi.single i 1) * (v i * h₁ r)) := by rw [hε1]
  rw [hswap1]
  simp_rw [hε_lin, hε_v]
  ring_nf

/-- **Exact multiscale hyperbolic-to-parabolic asymptotic matching ((1), (3),
(4), (5), (6)–(7))**: for any $C^2$ profile `φ₀` and
`ε ≠ 0`, both the $O(1)$ and $O(\varepsilon)$ terms of `hyperbolicOperator` applied to
`twoTermAnsatz` cancel identically, and the $h_1^*$-projection equals `ε^2` times the parabolic
operator (5) plus an explicit $O(\varepsilon^3)$ time-variation remainder. -/
theorem dotProduct_hyperbolicOperator_twoTermAnsatz {ν κ : Type*} [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {D : κ → Matrix ν ν ℝ} {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {ε : ℝ} (hε : ε ≠ 0) {φ₀ : (κ → ℝ) → ℝ → ℝ} {x : κ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ₀)
      (movingCoord (driftVelocity D h₁ h₁s) ε x t, t)) :
    let v := driftVelocity D h₁ h₁s
    let ζ := movingCoord v ε x t
    let Ψ := shiftedTransportMatrix D h₁ h₁s
    let M := dispersionMatrix D G h₁ h₁s
    (hyperbolicOperator D A ε (twoTermAnsatz D G h₁ h₁s ε φ₀) x t) ⬝ᵥ h₁s =
      ε ^ 2 * parabolicOperator M φ₀ ζ t +
        ε ^ 3 * ∑ j : κ, deriv (fun s ↦ fderiv ℝ (fun w ↦ φ₀ w s) ζ (Pi.single j 1)) t *
          ((G *ᵥ (Ψ j *ᵥ h₁)) ⬝ᵥ h₁s) := by
  intro v ζ Ψ M
  rw [hyperbolicOperator_twoTermAnsatz_eq hpair hG hε hφ]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, sum_dotProduct,
    hpair.dotProduct_eq_one, mul_one]
  have hM_sum : ∑ i : κ, ∑ j : κ,
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) *
        (((Ψ i * G * Ψ j) *ᵥ h₁) ⬝ᵥ h₁s) =
      ∑ i : κ, ∑ j : κ, M i j *
        fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1) := by
    let D2 : κ → κ → ℝ := fun i j ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ₀ z t) w (Pi.single j 1)) ζ (Pi.single i 1)
    let b : κ → κ → ℝ := fun i j ↦ ((Ψ i * G * Ψ j) *ᵥ h₁) ⬝ᵥ h₁s
    have hD2_symm : ∀ i j : κ, D2 j i = D2 i j := fun i j ↦ by
      dsimp only [D2, ζ]
      exact fderiv_partial_symm (by simpa only [v] using hφ) j i
    have hswap : (∑ i : κ, ∑ j : κ, D2 i j * b j i) = ∑ i : κ, ∑ j : κ, D2 i j * b i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hD2_symm i j]
    calc ∑ i : κ, ∑ j : κ, D2 i j * b i j
        = (∑ i : κ, ∑ j : κ, D2 i j * b i j + ∑ i : κ, ∑ j : κ, D2 i j * b j i) / 2 := by
            rw [hswap]; ring
      _ = ∑ i : κ, ∑ j : κ, ((b i j + b j i) / 2) * D2 i j := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : κ, ∑ j : κ, M i j * D2 i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [M, dispersionMatrix_apply, Matrix.add_mulVec, add_dotProduct, b, Ψ]
  rw [hM_sum, parabolicOperator_def]

/-- When `φ₀` solves the limit parabolic equation `parabolicOperator M φ₀ ζ t = 0` ((5)),
the `h₁*`-projected residual of `twoTermAnsatz` vanishes through order `O(ε^2)` and reduces to pure
`O(ε^3)`. -/
theorem dotProduct_hyperbolicOperator_twoTermAnsatz_of_parabolic {ν κ : Type*} [Fintype ν]
    [DecidableEq ν] [Fintype κ] [DecidableEq κ] {D : κ → Matrix ν ν ℝ} {A G : Matrix ν ν ℝ}
    {h₁ h₁s : ν → ℝ} (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {ε : ℝ} (hε : ε ≠ 0) {φ₀ : (κ → ℝ) → ℝ → ℝ} {x : κ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ₀)
      (movingCoord (driftVelocity D h₁ h₁s) ε x t, t))
    (hpar : parabolicOperator (dispersionMatrix D G h₁ h₁s) φ₀
      (movingCoord (driftVelocity D h₁ h₁s) ε x t) t = 0) :
    let v := driftVelocity D h₁ h₁s
    let ζ := movingCoord v ε x t
    let Ψ := shiftedTransportMatrix D h₁ h₁s
    (hyperbolicOperator D A ε (twoTermAnsatz D G h₁ h₁s ε φ₀) x t) ⬝ᵥ h₁s =
      ε ^ 3 * ∑ j : κ, deriv (fun s ↦ fderiv ℝ (fun w ↦ φ₀ w s) ζ (Pi.single j 1)) t *
        ((G *ᵥ (Ψ j *ᵥ h₁)) ⬝ᵥ h₁s) := by
  intro v ζ Ψ
  rw [dotProduct_hyperbolicOperator_twoTermAnsatz hpair hG hε hφ, hpar, mul_zero, zero_add]

end AsymptoticMatching

end Papers.arxiv_2110_05082
