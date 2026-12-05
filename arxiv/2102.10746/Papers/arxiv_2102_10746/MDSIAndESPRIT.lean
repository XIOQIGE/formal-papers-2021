module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew
   Zhang, Jie Zeng, Ren Ping Liu, "Joint Estimation of Multipath Angles and Delays for
   Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends", arXiv:2102.10746 (v1),
   https://arxiv.org/abs/2102.10746, DOI: https://doi.org/10.1109/TWC.2021.3061159. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10746.VerticalBeamSelection
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# MDSI Virtual Frequency Invariance, Subspace Decomposition, ESPRIT, and Horizontal MUSIC

Sections III.C and IV.A of Lin et al., `arXiv:2102.10746v1`, under standard Lean axioms: MDSI
virtual frequency invariance & interpolation (`virtualVertSpacing`, `virtualRadius`,
`horizBesselApprox`, `mdsiReconstruct`), space-time response & subspace factorization
(`delayPhaseMat`, `refSteeringMat`, `spaceTimeResponseMat`, `subspace_factor_existsUnique`),
delay & angle ESPRIT (`delaySelMat`, `delayRotMat`, `signalSubspace_delay_shift`, `pencilF0`,
`pencilF1`, `angleSelMat`, `vertSelMat`, `angleRotMat`, `signalSubspace_angle_pencil`), and
horizontal MUSIC (`horizSelMat`, `music_nullspace_orthogonality`).
-/

public section

namespace Papers.arxiv_2102_10746

open Matrix
open scoped Kronecker ComplexOrder

/-! ### 1. MDSI Virtual Frequency Invariance and Linear Spatial Interpolation -/

/-- Virtual vertical layer spacing `h_{vi,m} = f₀ h / f_m` (eq. (702)). -/
noncomputable def virtualVertSpacing (f₀ f_m h : ℝ) : ℝ := f₀ * h / f_m
theorem virtualVertSpacing_def : virtualVertSpacing = fun f₀ f_m h ↦ f₀ * h / f_m := by rfl
@[simp] theorem virtualVertSpacing_apply (f₀ f_m h : ℝ) :
    virtualVertSpacing f₀ f_m h = f₀ * h / f_m := by rfl

/-- Virtual UCA radius `r_{vi,m} = f₀ r / f_m` (eq. (702)). -/
noncomputable def virtualRadius (f₀ f_m r : ℝ) : ℝ := f₀ * r / f_m
theorem virtualRadius_def : virtualRadius = fun f₀ f_m r ↦ f₀ * r / f_m := by rfl
@[simp] theorem virtualRadius_apply (f₀ f_m r : ℝ) :
    virtualRadius f₀ f_m r = f₀ * r / f_m := by rfl

/-- Virtual vertical array response matches reference frequency `f₀` when `f_m ≠ 0`. -/
theorem vertSteering_virtual (N_V : ℕ) {f_m : ℝ} (hf : f_m ≠ 0) (f₀ h c θ : ℝ) :
    vertSteering N_V f_m (virtualVertSpacing f₀ f_m h) c θ = vertSteering N_V f₀ h c θ := by
  ext n_V; simp only [vertSteering_apply, virtualVertSpacing_apply]; congr 3; field_simp [hf]

/-- Virtual vertical beamspace steering equals reference `ã_{V,0}(θ)` (eq. (711)). -/
theorem vertTransformedSteering_virtual (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    {f_m : ℝ} (hf : f_m ≠ 0) (f₀ h c θ : ℝ) :
    vertTransformedSteering N_V η f_m (virtualVertSpacing f₀ f_m h) c θ =
      vertTransformedSteering N_V η f₀ h c θ := by
  rw [vertTransformedSteering_def, vertTransformedSteering_def, vertSteering_virtual N_V hf]

/-- Virtual horizontal UCA array response matches reference frequency `f₀` when `f_m ≠ 0`. -/
theorem horizSteering_virtual (N_H : ℕ) {f_m : ℝ} (hf : f_m ≠ 0) (f₀ r c φ θ : ℝ) :
    horizSteering N_H f_m (virtualRadius f₀ f_m r) c φ θ = horizSteering N_H f₀ r c φ θ := by
  ext n_H; simp only [horizSteering_apply, virtualRadius_apply]; congr 3; field_simp [hf]

/-- Virtual horizontal phase-mode steering equals reference `ã_{H,0}(φ, θ)` when `f_m ≠ 0`. -/
theorem horizTransformedSteering_virtual (N_H P : ℕ) {f_m : ℝ} (hf : f_m ≠ 0) (f₀ r c φ θ : ℝ) :
    horizTransformedSteering N_H P f_m (virtualRadius f₀ f_m r) c φ θ =
      horizTransformedSteering N_H P f₀ r c φ θ := by
  rw [horizTransformedSteering_def, horizTransformedSteering_def, horizSteering_virtual N_H hf]

/-- Bessel principal-mode steering `j^p J_p(2π f r sin θ / c) e^{-j p φ}` (eq. (716)). -/
noncomputable def horizBesselApprox (P : ℕ) (f r c φ θ : ℝ) : Fin (2 * P + 1) → ℂ :=
  fun p ↦ Complex.I ^ (phaseModeOrder P p) *
    (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
    Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ))
theorem horizBesselApprox_def (P : ℕ) (f r c φ θ : ℝ) :
    horizBesselApprox P f r c φ θ = fun p ↦ Complex.I ^ (phaseModeOrder P p) *
      (Real.besselJ (phaseModeOrder P p : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
      Complex.exp (-Complex.I * ↑(phaseModeOrder P p) * (φ : ℂ)) := by rfl
@[simp] theorem horizBesselApprox_apply (P : ℕ) (f r c φ θ : ℝ) (p : Fin (2 * P + 1)) :
    horizBesselApprox P f r c φ θ p = Complex.I ^ ((p : ℤ) - (P : ℤ)) *
      (Real.besselJ (((p : ℤ) - (P : ℤ) : ℤ) : ℝ) (2 * Real.pi * f * r * Real.sin θ / c) : ℂ) *
      Complex.exp (-Complex.I * ↑((p : ℤ) - (P : ℤ)) * (φ : ℂ)) := by
  rw [horizBesselApprox_def]; simp [phaseModeOrder_apply]

/-- Virtual horizontal Bessel steering matches reference frequency `f₀` (eq. (718)). -/
theorem horizBesselApprox_virtual (P : ℕ) {f_m : ℝ} (hf : f_m ≠ 0) (f₀ r c φ θ : ℝ) :
    horizBesselApprox P f_m (virtualRadius f₀ f_m r) c φ θ = horizBesselApprox P f₀ r c φ θ := by
  ext p; simp only [horizBesselApprox_def, virtualRadius_apply]
  rw [show 2 * Real.pi * f_m * (f₀ * r / f_m) * Real.sin θ / c =
    2 * Real.pi * f₀ * r * Real.sin θ / c by field_simp [hf]]

/-- Multidimensional spatial linear interpolation `ỹ_{s2,m}` (eqs. (743)–(750)). -/
noncomputable def mdsiReconstruct (N_B P : ℕ) (f₀ f_m r h : ℝ)
    (y : Fin N_B × Fin (2 * P + 1) → ℂ) (qp : Fin N_B × Fin (2 * P + 1)) : ℂ :=
  let k := (finProdFinEquiv qp : ℕ)
  let Δ : ℂ × ℂ := if hk : k + (2 * P + 1) < N_B * (2 * P + 1) then
      (y (finProdFinEquiv.symm ⟨k + 1, by have := (finProdFinEquiv qp).isLt; omega⟩) - y qp,
       y (finProdFinEquiv.symm ⟨k + (2 * P + 1), hk⟩) - y qp)
    else if _ : 2 * P + 1 ≤ k then
      (y qp - y (finProdFinEquiv.symm ⟨k - 1, by have := (finProdFinEquiv qp).isLt; omega⟩),
       y qp - y (finProdFinEquiv.symm ⟨k - (2 * P + 1),
         by have := (finProdFinEquiv qp).isLt; omega⟩))
    else (0, 0)
  y qp + ((virtualRadius f₀ f_m r / r : ℝ) : ℂ) * Δ.1 +
    ((virtualVertSpacing f₀ f_m h / h : ℝ) : ℂ) * Δ.2
theorem mdsiReconstruct_def (N_B P : ℕ) (f₀ f_m r h : ℝ)
    (y : Fin N_B × Fin (2 * P + 1) → ℂ) (qp : Fin N_B × Fin (2 * P + 1)) :
    mdsiReconstruct N_B P f₀ f_m r h y qp =
      let k := (finProdFinEquiv qp : ℕ)
      let Δ : ℂ × ℂ := if hk : k + (2 * P + 1) < N_B * (2 * P + 1) then
          (y (finProdFinEquiv.symm ⟨k + 1, by have := (finProdFinEquiv qp).isLt; omega⟩) - y qp,
           y (finProdFinEquiv.symm ⟨k + (2 * P + 1), hk⟩) - y qp)
        else if _ : 2 * P + 1 ≤ k then
          (y qp - y (finProdFinEquiv.symm ⟨k - 1, by have := (finProdFinEquiv qp).isLt; omega⟩),
           y qp - y (finProdFinEquiv.symm ⟨k - (2 * P + 1),
             by have := (finProdFinEquiv qp).isLt; omega⟩))
        else (0, 0)
      y qp + ((virtualRadius f₀ f_m r / r : ℝ) : ℂ) * Δ.1 +
        ((virtualVertSpacing f₀ f_m h / h : ℝ) : ℂ) * Δ.2 := by rfl

private theorem finProdFinEquiv_val {m n : ℕ} (qp : Fin m × Fin n) :
    (finProdFinEquiv qp : ℕ) = (qp.1 : ℕ) * n + (qp.2 : ℕ) := by simp [finProdFinEquiv]; ring

/-- Forward-difference evaluation of `mdsiReconstruct` when `(qp.1 : ℕ) + 1 < N_B`. -/
theorem mdsiReconstruct_apply_fwd {N_B : ℕ} (P : ℕ) (f₀ f_m r h : ℝ)
    (y : Fin N_B × Fin (2 * P + 1) → ℂ) (qp : Fin N_B × Fin (2 * P + 1))
    (hu : (qp.1 : ℕ) + 1 < N_B) :
    mdsiReconstruct N_B P f₀ f_m r h y qp =
      y qp + ((virtualRadius f₀ f_m r / r : ℝ) : ℂ) *
        (y (finProdFinEquiv.symm ⟨(finProdFinEquiv qp : ℕ) + 1, by
          have := finProdFinEquiv_val qp; have := qp.2.isLt; nlinarith⟩) - y qp) +
      ((virtualVertSpacing f₀ f_m h / h : ℝ) : ℂ) * (y (⟨(qp.1 : ℕ) + 1, hu⟩, qp.2) - y qp) := by
  have hk := finProdFinEquiv_val qp; have hp := qp.2.isLt
  have hlt : (finProdFinEquiv qp : ℕ) + (2 * P + 1) < N_B * (2 * P + 1) := by nlinarith
  rw [mdsiReconstruct_def]; dsimp only; rw [dite_eq_left hlt, show finProdFinEquiv.symm
    ⟨(finProdFinEquiv qp : ℕ) + (2 * P + 1), hlt⟩ = ((⟨(qp.1 : ℕ) + 1, hu⟩ : Fin N_B), qp.2)
    by rw [Equiv.symm_apply_eq]; apply Fin.ext; simp only [finProdFinEquiv_val]; ring]

/-- Backward-difference evaluation of `mdsiReconstruct` on `(qp.1 : ℕ) + 1 = N_B` (`2 ≤ N_B`). -/
theorem mdsiReconstruct_apply_bwd {N_B : ℕ} (hN_B : 2 ≤ N_B) (P : ℕ) (f₀ f_m r h : ℝ)
    (y : Fin N_B × Fin (2 * P + 1) → ℂ) (qp : Fin N_B × Fin (2 * P + 1))
    (hu : (qp.1 : ℕ) + 1 = N_B) :
    mdsiReconstruct N_B P f₀ f_m r h y qp =
      y qp + ((virtualRadius f₀ f_m r / r : ℝ) : ℂ) * (y qp - y (finProdFinEquiv.symm
        ⟨(finProdFinEquiv qp : ℕ) - 1, by have := (finProdFinEquiv qp).isLt; omega⟩)) +
      ((virtualVertSpacing f₀ f_m h / h : ℝ) : ℂ) *
        (y qp - y (⟨(qp.1 : ℕ) - 1, by omega⟩, qp.2)) := by
  have hk := finProdFinEquiv_val qp
  have hnot : ¬ ((finProdFinEquiv qp : ℕ) + (2 * P + 1) < N_B * (2 * P + 1)) := by
    have := congrArg (· * (2 * P + 1)) hu.symm; nlinarith
  have hge : 2 * P + 1 ≤ (finProdFinEquiv qp : ℕ) := by nlinarith
  rw [mdsiReconstruct_def]; dsimp only
  rw [dite_eq_right hnot, dite_eq_left hge, show finProdFinEquiv.symm
    ⟨(finProdFinEquiv qp : ℕ) - (2 * P + 1), by have := (finProdFinEquiv qp).isLt; omega⟩ =
    ((⟨(qp.1 : ℕ) - 1, by omega⟩ : Fin N_B), qp.2) by
      rw [Equiv.symm_apply_eq]; apply Fin.ext; simp only [finProdFinEquiv_val]
      zify [show 1 ≤ (qp.1 : ℕ) by omega,
        show 2 * P + 1 ≤ (qp.1 : ℕ) * (2 * P + 1) + (qp.2 : ℕ) by linarith]; ring]

/-- Constant spatial signals are fixed by `mdsiReconstruct`. -/
theorem mdsiReconstruct_const (N_B P : ℕ) (f₀ f_m r h : ℝ) (c₀ : ℂ) :
    mdsiReconstruct N_B P f₀ f_m r h (fun _ ↦ c₀) = fun _ ↦ c₀ := by
  ext qp; rw [mdsiReconstruct_def]; dsimp only; split_ifs <;> simp

/-! ### 2. Space-Time Response Matrix and Signal-Subspace Decomposition -/

/-- Subcarrier delay phase matrix `[Γ]_{m,l} = exp(-j 2π f_m τ_l)` (eq. (775)). -/
noncomputable def delayPhaseMat (G : OfdmGrid) {M N_p : ℕ}
    (paths : Fin N_p → PropagationPath) : Matrix (Fin M) (Fin N_p) ℂ :=
  Matrix.of fun m l ↦
    Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G (m : ℕ) * (paths l).delay : ℝ))
theorem delayPhaseMat_def (G : OfdmGrid) {M N_p : ℕ} (paths : Fin N_p → PropagationPath) :
    (delayPhaseMat G paths : Matrix (Fin M) (Fin N_p) ℂ) = Matrix.of fun (m : Fin M) l ↦
      Complex.exp (-Complex.I *
        ↑(2 * Real.pi * subcarrierFreq G (m : ℕ) * (paths l).delay : ℝ)) := by rfl
@[simp] theorem delayPhaseMat_apply (G : OfdmGrid) {M N_p : ℕ} (paths : Fin N_p → PropagationPath)
    (m : Fin M) (l : Fin N_p) : delayPhaseMat G paths m l = Complex.exp (-Complex.I *
      ↑(2 * Real.pi * (G.baseFreq + (m : ℝ) * G.spacing) * (paths l).delay : ℝ)) := by
  rw [delayPhaseMat_def, Matrix.of_apply, subcarrierFreq_apply]

/-- Reference-frequency beamspace steering matrix `Ã ∈ ℂ^{(N_B × (2P+1)) × N_p}` (eq. (777)). -/
noncomputable def refSteeringMat (A : CylindricalArray) (G : OfdmGrid) {N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath) :
    Matrix (Fin N_B × Fin (2 * P + 1)) (Fin N_p) ℂ :=
  Matrix.of fun pq l ↦
    vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
      (paths l).elevation pq.1 * horizTransformedSteering A.numHorizAntennas P G.baseFreq
      A.radius G.lightSpeed (paths l).azimuth (paths l).elevation pq.2
theorem refSteeringMat_def (A : CylindricalArray) (G : OfdmGrid) {N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath) :
    refSteeringMat A G P η paths = Matrix.of fun pq l ↦
      vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
        (paths l).elevation pq.1 * horizTransformedSteering A.numHorizAntennas P G.baseFreq
        A.radius G.lightSpeed (paths l).azimuth (paths l).elevation pq.2 := by rfl
@[simp] theorem refSteeringMat_apply (A : CylindricalArray) (G : OfdmGrid) {N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    (pq : Fin N_B × Fin (2 * P + 1)) (l : Fin N_p) : refSteeringMat A G P η paths pq l =
      vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
        (paths l).elevation pq.1 * horizTransformedSteering A.numHorizAntennas P G.baseFreq
        A.radius G.lightSpeed (paths l).azimuth (paths l).elevation pq.2 := by rfl

/-- Space-time response matrix `U = Γ ⋄ Ã` (eq. (775)). -/
noncomputable def spaceTimeResponseMat (A : CylindricalArray) (G : OfdmGrid) (M : ℕ)
    {N_B N_p : ℕ} (P : ℕ) (η : Fin N_B → Fin A.numVertLayers)
    (paths : Fin N_p → PropagationPath) :
    Matrix (Fin M × (Fin N_B × Fin (2 * P + 1))) (Fin N_p) ℂ :=
  (delayPhaseMat G paths).khatriRao (refSteeringMat A G P η paths)
theorem spaceTimeResponseMat_def (A : CylindricalArray) (G : OfdmGrid) (M : ℕ)
    {N_B N_p : ℕ} (P : ℕ) (η : Fin N_B → Fin A.numVertLayers)
    (paths : Fin N_p → PropagationPath) : spaceTimeResponseMat A G M P η paths =
      (delayPhaseMat G paths).khatriRao (refSteeringMat A G P η paths) := by rfl
@[simp] theorem spaceTimeResponseMat_apply (A : CylindricalArray) (G : OfdmGrid) (M : ℕ)
    {N_B N_p : ℕ} (P : ℕ) (η : Fin N_B → Fin A.numVertLayers)
    (paths : Fin N_p → PropagationPath) (p : Fin M × (Fin N_B × Fin (2 * P + 1)))
    (l : Fin N_p) : spaceTimeResponseMat A G M P η paths p l =
      delayPhaseMat G paths p.1 l * refSteeringMat A G P η paths p.2 l := by
  rw [spaceTimeResponseMat_def, Matrix.khatriRao_apply]

/-- Noise-subspace orthogonality `E_nᴴ * U = 0` from covariance EVD (eqs. (786)–(806)). -/
theorem noiseSubspace_conjTranspose_mul_eq_zero {m k r : Type*}
    [Fintype m] [Fintype k] [Fintype r] [DecidableEq m]
    {U : Matrix m k ℂ} {Λ_d : Matrix k k ℂ} {E_s : Matrix m k ℂ} {E_n : Matrix m r ℂ}
    {Sigma_s : Matrix k k ℂ} {σ_n : ℝ}
    (hR : U * Λ_d * Uᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) =
      E_s * Sigma_s * E_sᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • (E_n * E_nᴴ))
    (hComplete : E_s * E_sᴴ + E_n * E_nᴴ = 1) (hOrth : E_sᴴ * E_n = 0)
    (hΛ : Λ_d.PosDef) : E_nᴴ * U = 0 := by
  have hDiff : U * Λ_d * Uᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • (E_s * E_sᴴ) = E_s * Sigma_s * E_sᴴ :=
    add_right_cancel <| by
      rwa [show ((σ_n ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) = ((σ_n ^ 2 : ℝ) : ℂ) • (E_s * E_sᴴ) +
        ((σ_n ^ 2 : ℝ) : ℂ) • (E_n * E_nᴴ) by rw [← hComplete, smul_add], ← add_assoc] at hR
  have hQuad : (E_nᴴ * U) * Λ_d * (E_nᴴ * U)ᴴ = 0 := by
    have hm := congr_arg (fun M : Matrix m m ℂ ↦ E_nᴴ * M * E_n) hDiff
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      hOrth, Matrix.mul_zero, smul_zero, add_zero] at hm
    simpa only [Matrix.mul_assoc, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using hm
  ext i j; let X : Matrix r k ℂ := E_nᴴ * U; let w : k → ℂ := fun a ↦ star (X i a)
  have hdiag : star w ⬝ᵥ (Λ_d *ᵥ w) = 0 := by
    rw [← show (X * Λ_d * Xᴴ) i i = 0 by rw [hQuad]; rfl]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, w,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  have hw0 : w = 0 := by
    by_contra hne; have := hΛ.re_dotProduct_pos hne
    simp only [RCLike.re_to_complex, hdiag, Complex.zero_re, lt_self_iff_false] at this
  simpa [X, w] using congr_arg star (congr_fun hw0 j)

private theorem isUnit_of_mulVec_injective {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix k k ℂ} (hS : Function.Injective S.mulVec) : IsUnit S := by
  let e := LinearEquiv.ofInjectiveEndo (Matrix.toLin' S)
    fun _ _ h ↦ hS (by simpa [Matrix.toLin'_apply] using h)
  have hmk : ∀ A B : (k → ℂ) →ₗ[ℂ] (k → ℂ), A * B = LinearMap.id →
      LinearMap.toMatrix' A * LinearMap.toMatrix' B = 1 := fun A B h ↦ by
    rw [← LinearMap.toMatrix'_mul, h, LinearMap.toMatrix'_id]
  refine ⟨⟨S, LinearMap.toMatrix' (e.symm : (k → ℂ) →ₗ[ℂ] (k → ℂ)), ?_, ?_⟩, rfl⟩
  · nth_rw 1 [← LinearMap.toMatrix'_toLin' S]; exact hmk _ _ (LinearMap.ext e.apply_symm_apply)
  · nth_rw 1 [← LinearMap.toMatrix'_toLin' S]; exact hmk _ _ (LinearMap.ext e.symm_apply_apply)

/-- Unique invertible signal-subspace factorization `∃! T, IsUnit T ∧ E_s = U * T` (eq. (810)). -/
theorem subspace_factor_existsUnique {m k r : Type*}
    [Fintype m] [Fintype k] [Fintype r] [DecidableEq m] [DecidableEq k]
    {U : Matrix m k ℂ} {Λ_d : Matrix k k ℂ} {E_s : Matrix m k ℂ} {E_n : Matrix m r ℂ}
    {Sigma_s : Matrix k k ℂ} {σ_n : ℝ}
    (hR : U * Λ_d * Uᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) =
      E_s * Sigma_s * E_sᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • (E_n * E_nᴴ))
    (hComplete : E_s * E_sᴴ + E_n * E_nᴴ = 1) (hOrth : E_sᴴ * E_n = 0)
    (hΛ : Λ_d.PosDef) (hU : Function.Injective U.mulVec) :
    ∃! T : Matrix k k ℂ, IsUnit T ∧ E_s = U * T := by
  have hEnU := noiseSubspace_conjTranspose_mul_eq_zero hR hComplete hOrth hΛ
  let S : Matrix k k ℂ := E_sᴴ * U
  have hEsS : E_s * S = U := by
    simpa [S, Matrix.add_mul, Matrix.mul_assoc, hEnU] using congr_arg (· * U) hComplete
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp <| isUnit_of_mulVec_injective fun _ _ hv ↦
    hU <| by rw [← hEsS, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec]
  have hST := Matrix.mul_nonsing_inv S hdet
  have hEs_eq : E_s = U * S⁻¹ := by rw [← Matrix.mul_one E_s, ← hST, ← Matrix.mul_assoc, hEsS]
  refine ⟨S⁻¹, ⟨⟨⟨S⁻¹, S, Matrix.nonsing_inv_mul S hdet, hST⟩, rfl⟩, hEs_eq⟩,
    fun T' ⟨_, hT'⟩ ↦ ?_⟩
  ext i j; exact congr_fun (hU <| funext fun a ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congr_fun (congr_fun (hT'.symm.trans hEs_eq) a) j) i

/-! ### 3. Delay ESPRIT (Section IV.A.1) -/

/-- Delay selection matrix `J_D = diag(1_{α}^T, ..., 1_{α}^T)` (eq. (822)). -/
def delaySelMat (M : ℕ) (α : Type*) : Matrix (Fin M) (Fin M × α) ℂ :=
  Matrix.of fun m q ↦ if m = q.1 then 1 else 0
theorem delaySelMat_def (M : ℕ) (α : Type*) :
    delaySelMat M α = Matrix.of fun m q ↦ if m = q.1 then 1 else 0 := by rfl
@[simp] theorem delaySelMat_apply (M : ℕ) (α : Type*) (m : Fin M) (q : Fin M × α) :
    delaySelMat M α m q = if m = q.1 then 1 else 0 := by rfl

/-- Delay rotation matrix `Θ_D = diag(exp(-j 2π Δ_F τ_l))` (eq. (834)). -/
noncomputable def delayRotMat (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  Matrix.diagonal fun l ↦
    Complex.exp (-Complex.I * ↑(2 * Real.pi * G.spacing * (paths l).delay : ℝ))
theorem delayRotMat_def (G : OfdmGrid) {N_p : ℕ} (paths : Fin N_p → PropagationPath) :
    delayRotMat G paths = Matrix.diagonal fun l ↦
      Complex.exp (-Complex.I * ↑(2 * Real.pi * G.spacing * (paths l).delay : ℝ)) := by rfl
@[simp] theorem delayRotMat_apply (G : OfdmGrid) {N_p : ℕ} (paths : Fin N_p → PropagationPath)
    (l₁ l₂ : Fin N_p) : delayRotMat G paths l₁ l₂ = if l₁ = l₂ then
      Complex.exp (-Complex.I * ↑(2 * Real.pi * G.spacing * (paths l₁).delay : ℝ)) else 0 := by
  rw [delayRotMat_def]; simp [Matrix.diagonal_apply]

/-- Entrywise evaluation of the delay submatrix `U_D = J_D * U`. -/
theorem delaySubmat_apply (A : CylindricalArray) (G : OfdmGrid) {M N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    (m : Fin M) (l : Fin N_p) :
    (delaySelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths) m l =
      delayPhaseMat G paths m l *
        ∑ pq : Fin N_B × Fin (2 * P + 1), refSteeringMat A G P η paths pq l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun m' _ ↦ ?_).trans <| by
    simpa only [Finset.mem_univ, ite_true] using Finset.sum_ite_eq (Finset.univ : Finset (Fin M))
      m fun m' ↦ delayPhaseMat G paths m' l * ∑ pq, refSteeringMat A G P η paths pq l
  by_cases hm : m = m'
  · subst hm; simp only [delaySelMat_apply, ite_true, one_mul, spaceTimeResponseMat_apply,
      Finset.mul_sum]
  · simp only [delaySelMat_apply, hm, ite_false, zero_mul, Finset.sum_const_zero]

/-- Row-shift invariance of `U_D = J_D * U` across adjacent subcarriers (eq. (832)). -/
theorem delaySubmat_row_succ (A : CylindricalArray) (G : OfdmGrid) {M N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    {m : ℕ} (hm1 : m + 1 < M) :
    (delaySelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths).row ⟨m + 1, hm1⟩ =
      ((delaySelMat M (Fin N_B × Fin (2 * P + 1)) *
          spaceTimeResponseMat A G M P η paths) * delayRotMat G paths).row
        ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  ext l; simp only [Matrix.row_apply, delayRotMat_def, Matrix.mul_diagonal, delaySubmat_apply]
  rw [show delayPhaseMat G paths ⟨m + 1, hm1⟩ l =
      delayPhaseMat G paths ⟨m, Nat.lt_of_succ_lt hm1⟩ l *
        Complex.exp (-Complex.I * ↑(2 * Real.pi * G.spacing * (paths l).delay : ℝ)) by
    rw [delayPhaseMat_apply, delayPhaseMat_apply, ← Complex.exp_add]; congr 1; dsimp only
    push_cast; ring]; ring

/-- Delay ESPRIT shift-invariance on the signal subspace `E_D = J_D * E_s` (eq. (844)). -/
theorem signalSubspace_delay_shift (A : CylindricalArray) (G : OfdmGrid) {M N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    {E_s : Matrix (Fin M × (Fin N_B × Fin (2 * P + 1))) (Fin N_p) ℂ}
    {T : Matrix (Fin N_p) (Fin N_p) ℂ}
    (hT : IsUnit T) (hEs : E_s = spaceTimeResponseMat A G M P η paths * T)
    {m : ℕ} (hm1 : m + 1 < M) :
    (delaySelMat M (Fin N_B × Fin (2 * P + 1)) * E_s).row ⟨m + 1, hm1⟩ =
      ((delaySelMat M (Fin N_B × Fin (2 * P + 1)) * E_s) *
          (T⁻¹ * delayRotMat G paths * T)).row ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  have hTTinv := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hrow := delaySubmat_row_succ A G (M := M) P η paths hm1
  ext l; simp only [Matrix.row_apply]; rw [hEs]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T, hTTinv, Matrix.one_mul,
    ← Matrix.mul_assoc (delaySelMat M (Fin N_B × Fin (2 * P + 1))),
    show delaySelMat M (Fin N_B × Fin (2 * P + 1)) * (spaceTimeResponseMat A G M P η paths *
        (delayRotMat G paths * T)) =
      ((delaySelMat M (Fin N_B × Fin (2 * P + 1)) * spaceTimeResponseMat A G M P η paths) *
        delayRotMat G paths) * T by simp only [Matrix.mul_assoc],
    Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    congr_arg (· * T k l) (by simpa [Matrix.row_apply] using congr_fun hrow k)

/-- Exact unambiguous delay recovery from an eigenvalue `exp(-j 2π Δ_F τ)` (eq. (857)). -/
theorem delay_recovery_of_eigenvalue (G : OfdmGrid) (hΔ : 0 < G.spacing) {τ : ℝ}
    (hτ : |2 * Real.pi * G.spacing * τ| < Real.pi) :
    ((Complex.I * Complex.log (Complex.exp (-Complex.I * ↑(2 * Real.pi * G.spacing * τ)))) /
      (2 * Real.pi * G.spacing)).re = τ := by
  have habs := abs_lt.mp hτ
  rw [Complex.log_exp (by simpa [neg_mul] using habs.2) (by
    have : -(2 * Real.pi * G.spacing * τ) ≤ Real.pi := by linarith [habs.1]
    simpa [neg_mul] using this), show Complex.I * (-Complex.I * ↑(2 * Real.pi * G.spacing * τ)) =
      ↑(2 * Real.pi * G.spacing * τ) by rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring,
    show ((2 : ℂ) * ↑Real.pi * ↑G.spacing) = ↑(2 * Real.pi * G.spacing) by push_cast; rfl,
    ← Complex.ofReal_div]
  simp [mul_div_cancel_left₀ τ (by positivity : (2 * Real.pi * G.spacing : ℝ) ≠ 0)]

/-! ### 4. Angle ESPRIT and Horizontal MUSIC (Section IV.A.2) -/

/-- Vertical phase angle `g(θ) = 2π f₀ h cos θ / c` (eq. (881)). -/
noncomputable def vertBeamPhaseAngle (f₀ h c θ : ℝ) : ℝ := 2 * Real.pi * f₀ * h * Real.cos θ / c
theorem vertBeamPhaseAngle_def :
    vertBeamPhaseAngle = fun f₀ h c θ ↦ 2 * Real.pi * f₀ * h * Real.cos θ / c := by rfl
@[simp] theorem vertBeamPhaseAngle_apply (f₀ h c θ : ℝ) :
    vertBeamPhaseAngle f₀ h c θ = 2 * Real.pi * f₀ * h * Real.cos θ / c := by rfl

/-- Unconditional product identity for the vertical Dirichlet kernel (used in eq. (877)). -/
theorem vertTransformedSteering_sin_mul {N_V N_B : ℕ} (hN_V : 0 < N_V)
    (η : Fin N_B → Fin N_V) (f₀ h c θ : ℝ) (u : Fin N_B) :
    (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.sin ((vertBeamPhaseAngle f₀ h c θ -
          2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) / 2) : ℝ) : ℂ) *
      vertTransformedSteering N_V η f₀ h c θ u =
      (Real.sin ((N_V : ℝ) * vertBeamPhaseAngle f₀ h c θ / 2) : ℂ) := by
  set g := vertBeamPhaseAngle f₀ h c θ; set k₁ := (η u : ℕ) + 1
  set δ := g - 2 * Real.pi * (k₁ : ℝ) / (N_V : ℝ)
  have hshift : (N_V : ℝ) * δ / 2 = (N_V : ℝ) * g / 2 - (k₁ : ℝ) * Real.pi := by
    dsimp [δ]; field_simp [(Nat.cast_ne_zero.mpr hN_V.ne')]
  change (((-1 : ℝ) ^ k₁ * Real.sin (δ / 2) : ℝ) : ℂ) * _ = _
  by_cases hsin : Real.sin (δ / 2) = 0
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hg : (N_V : ℝ) * g / 2 = (((N_V : ℤ) * m + (k₁ : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [show (N_V : ℝ) * δ / 2 = (N_V : ℝ) * (δ / 2) by ring, ← hm] at hshift
      push_cast; linarith
    rw [hsin, mul_zero, Complex.ofReal_zero, zero_mul, hg, Real.sin_int_mul_pi,
      Complex.ofReal_zero]
  · rw [vertTransformedSteering_eq_dirichlet hN_V η f₀ h c θ u hsin, ← Complex.ofReal_mul]
    congr 1; change (-1 : ℝ) ^ k₁ * Real.sin (δ / 2) *
        (Real.sin ((N_V : ℝ) * δ / 2) / Real.sin (δ / 2)) = Real.sin ((N_V : ℝ) * g / 2)
    rw [(congrArg Real.sin hshift).trans (Real.sin_sub_nat_mul_pi _ k₁),
      show (-1 : ℝ) ^ k₁ * Real.sin (δ / 2) * ((-1 : ℝ) ^ k₁ *
        Real.sin ((N_V : ℝ) * g / 2) / Real.sin (δ / 2)) = ((-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₁) *
          (Real.sin (δ / 2) / Real.sin (δ / 2)) * Real.sin ((N_V : ℝ) * g / 2) by ring,
      ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, div_self hsin, one_mul, one_mul]

/-- Two-beam recurrence relation for `vertTransformedSteering` (eq. (877)). -/
theorem vertTransformedSteering_recurrence {N_V N_B : ℕ} (hN_V : 0 < N_V)
    (η : Fin N_B → Fin N_V) (f₀ h c θ : ℝ) (u₁ u₂ : Fin N_B) :
    (((-1 : ℝ) ^ ((η u₁ : ℕ) + 1) *
        Real.sin ((vertBeamPhaseAngle f₀ h c θ -
          2 * Real.pi * (((η u₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) / 2) : ℝ) : ℂ) *
      vertTransformedSteering N_V η f₀ h c θ u₁ =
    (((-1 : ℝ) ^ ((η u₂ : ℕ) + 1) *
        Real.sin ((vertBeamPhaseAngle f₀ h c θ -
          2 * Real.pi * (((η u₂ : ℕ) + 1 : ℕ) : ℝ) / N_V) / 2) : ℝ) : ℂ) *
      vertTransformedSteering N_V η f₀ h c θ u₂ :=
  (vertTransformedSteering_sin_mul hN_V η f₀ h c θ u₁).trans
    (vertTransformedSteering_sin_mul hN_V η f₀ h c θ u₂).symm

/-- Elevation ESPRIT pencil matrix `F₀` with repaired angle `π k / N_V` (eqs. (884)–(891)). -/
noncomputable def pencilF0 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦ if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
      Real.cos (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
      Real.cos (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem pencilF0_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    pencilF0 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.cos (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.cos (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem pencilF0_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : pencilF0 N_V η ut u =
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.cos (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.cos (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

/-- Elevation ESPRIT pencil matrix `F₁` with repaired angle `π k / N_V` (eqs. (884)–(891)). -/
noncomputable def pencilF1 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦ if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
      Real.sin (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
      Real.sin (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem pencilF1_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    pencilF1 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.sin (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.sin (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem pencilF1_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : pencilF1 N_V η ut u =
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.sin (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.sin (Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

private theorem bidiag_mulVec {N_B : ℕ} (M : Matrix (Fin (N_B - 1)) (Fin N_B) ℂ)
    (f₀ f₁ : Fin N_B → ℂ) (hM : ∀ ut u, M ut u =
      if (u : ℕ) = (ut : ℕ) then f₀ u else if (u : ℕ) = (ut : ℕ) + 1 then f₁ u else 0)
    (v : Fin N_B → ℂ) (ut : Fin (N_B - 1)) (u₀ u₁ : Fin N_B)
    (h0 : (u₀ : ℕ) = (ut : ℕ)) (h1 : (u₁ : ℕ) = (ut : ℕ) + 1) :
    (M *ᵥ v) ut = f₀ u₀ * v u₀ + f₁ u₁ * v u₁ := by
  have hne : u₁ ≠ u₀ := fun h ↦ by have := congr_arg Fin.val h; omega
  have hterm : ∀ u, M ut u * v u =
      (if u = u₀ then f₀ u₀ * v u₀ else 0) + (if u = u₁ then f₁ u₁ * v u₁ else 0) := fun u ↦ by
    rw [hM]; by_cases ha : u = u₀
    · subst ha; simp [h0, hne.symm]
    · by_cases hb : u = u₁
      · subst hb; simp [h1, hne]
      · simp [show (u : ℕ) ≠ (ut : ℕ) from fun h ↦ ha (Fin.ext (h.trans h0.symm)),
          show (u : ℕ) ≠ (ut : ℕ) + 1 from fun h ↦ hb (Fin.ext (h.trans h1.symm)), ha, hb]
  simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem pencil_pair_sin (g x : ℝ) (s : ℕ) (z : ℂ) :
    (Real.sin (g / 2) : ℂ) * ((((-1 : ℝ) ^ s * Real.cos x : ℝ) : ℂ) * z) -
    (Real.cos (g / 2) : ℂ) * ((((-1 : ℝ) ^ s * Real.sin x : ℝ) : ℂ) * z) =
      (((-1 : ℝ) ^ s * Real.sin ((g - 2 * x) / 2) : ℝ) : ℂ) * z := by
  rw [← show Real.sin (g / 2) * ((-1 : ℝ) ^ s * Real.cos x) -
      Real.cos (g / 2) * ((-1 : ℝ) ^ s * Real.sin x) =
      (-1 : ℝ) ^ s * Real.sin ((g - 2 * x) / 2) by
    rw [show (g - 2 * x) / 2 = g / 2 - x by ring, Real.sin_sub]; ring]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]; ring

/-- Generalized pencil identity `sin(g/2) • (F₀ *ᵥ ã_V) = cos(g/2) • (F₁ *ᵥ ã_V)` (eq. (891)). -/
theorem pencilF0_mulVec_vertTransformedSteering_eq (N_V : ℕ) {N_B : ℕ}
    (η : Fin N_B → Fin N_V) (f₀ h c θ : ℝ) :
    Real.sin (vertBeamPhaseAngle f₀ h c θ / 2) •
        (pencilF0 N_V η *ᵥ vertTransformedSteering N_V η f₀ h c θ) =
      Real.cos (vertBeamPhaseAngle f₀ h c θ / 2) •
        (pencilF1 N_V η *ᵥ vertTransformedSteering N_V η f₀ h c θ) := by
  ext ut
  rcases Nat.eq_zero_or_pos N_V with rfl | hN_V
  · exact Fin.elim0 (η ⟨(ut : ℕ), by have := ut.isLt; omega⟩)
  · have hut := ut.isLt
    let u₀ : Fin N_B := ⟨(ut : ℕ), by omega⟩; let u₁ : Fin N_B := ⟨(ut : ℕ) + 1, by omega⟩
    let g := vertBeamPhaseAngle f₀ h c θ
    simp only [Pi.smul_apply, Complex.real_smul]
    rw [bidiag_mulVec (pencilF0 N_V η) _ _ (pencilF0_apply N_V η) _ ut u₀ u₁ rfl rfl,
      bidiag_mulVec (pencilF1 N_V η) _ _ (pencilF1_apply N_V η) _ ut u₀ u₁ rfl rfl]
    change (Real.sin (g / 2) : ℂ) * _ = (Real.cos (g / 2) : ℂ) * _
    apply sub_eq_zero.mp
    rw [mul_add, mul_add, show ∀ a b c' d : ℂ, (a + b) - (c' + d) = (a - c') + (b - d) from
      fun _ _ _ _ ↦ by ring, pencil_pair_sin, pencil_pair_sin]
    simp only [show ∀ k : ℕ, 2 * (Real.pi * (k : ℝ) / N_V) = 2 * Real.pi * (k : ℝ) / N_V by
      intro; ring]
    rw [show (-1 : ℝ) ^ (((η u₁ : ℕ) + 1) + 1) = -(-1 : ℝ) ^ ((η u₁ : ℕ) + 1) by
      rw [pow_succ]; ring, neg_mul, Complex.ofReal_neg, neg_mul,
      vertTransformedSteering_recurrence hN_V η f₀ h c θ u₀ u₁, add_neg_cancel]

/-- Tangent pencil relation `tan(g(θ)/2) • (F₀ *ᵥ ã_V) = F₁ *ᵥ ã_V` when `cos(g/2) ≠ 0`
(eq. (891)). -/
theorem tan_smul_pencilF0_mulVec_vertTransformedSteering (N_V : ℕ) {N_B : ℕ}
    (η : Fin N_B → Fin N_V) (f₀ h c θ : ℝ)
    (hcos : Real.cos (vertBeamPhaseAngle f₀ h c θ / 2) ≠ 0) :
    Real.tan (vertBeamPhaseAngle f₀ h c θ / 2) •
        (pencilF0 N_V η *ᵥ vertTransformedSteering N_V η f₀ h c θ) =
      pencilF1 N_V η *ᵥ vertTransformedSteering N_V η f₀ h c θ := by
  ext ut; have hrow := congr_fun (pencilF0_mulVec_vertTransformedSteering_eq N_V η f₀ h c θ) ut
  simp only [Pi.smul_apply, Complex.real_smul, Real.tan_eq_sin_div_cos,
    Complex.ofReal_div] at hrow ⊢
  rw [div_mul_eq_mul_div, hrow, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hcos)]

/-- Angle selection matrix `J_A = 1_M^T ⊗ I_α` summing across all `M` subcarriers (eq. (914)). -/
def angleSelMat (M : ℕ) (α : Type*) [DecidableEq α] : Matrix α (Fin M × α) ℂ :=
  Matrix.of fun a p ↦ if a = p.2 then 1 else 0
theorem angleSelMat_def (M : ℕ) (α : Type*) [DecidableEq α] :
    angleSelMat M α = Matrix.of fun a p ↦ if a = p.2 then 1 else 0 := by rfl
@[simp] theorem angleSelMat_apply (M : ℕ) (α : Type*) [DecidableEq α] (a : α)
    (p : Fin M × α) : angleSelMat M α a p = if a = p.2 then 1 else 0 := by rfl

/-- Vertical selection matrix `J_V = I_{N_B} ⊗ 1_{2P+1}^T` (repaired Kronecker order,
eq. (923)). -/
def vertSelMat (N_B P : ℕ) : Matrix (Fin N_B) (Fin N_B × Fin (2 * P + 1)) ℂ :=
  Matrix.of fun u pq ↦ if u = pq.1 then 1 else 0
theorem vertSelMat_def (N_B P : ℕ) :
    vertSelMat N_B P = Matrix.of fun u pq ↦ if u = pq.1 then 1 else 0 := by rfl
@[simp] theorem vertSelMat_apply (N_B P : ℕ) (u : Fin N_B) (pq : Fin N_B × Fin (2 * P + 1)) :
    vertSelMat N_B P u pq = if u = pq.1 then 1 else 0 := by rfl

/-- Explicit Kronecker factorization `J_V = I_{N_B} ⊗ 1_{2P+1}^T` (repaired order). -/
theorem vertSelMat_eq_kronecker (N_B P : ℕ) :
    vertSelMat N_B P = ((1 : Matrix (Fin N_B) (Fin N_B) ℂ) ⊗ₖ
      (onesCol (2 * P + 1))ᵀ).submatrix (fun u ↦ (u, 0)) id := by
  ext u pq; simp [Matrix.one_apply]

/-- Elevation angle rotation `Θ_V = diag(tan(g(θ_1)/2), ..., tan(g(θ_{N_p})/2))` (eq. (921)). -/
noncomputable def angleRotMat (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  Matrix.diagonal fun l ↦
    (Real.tan (vertBeamPhaseAngle G.baseFreq A.vertSpacing G.lightSpeed
      (paths l).elevation / 2) : ℂ)
theorem angleRotMat_def (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) :
    angleRotMat A G paths = Matrix.diagonal fun l ↦
      (Real.tan (vertBeamPhaseAngle G.baseFreq A.vertSpacing G.lightSpeed
        (paths l).elevation / 2) : ℂ) := by rfl
@[simp] theorem angleRotMat_apply (A : CylindricalArray) (G : OfdmGrid) {N_p : ℕ}
    (paths : Fin N_p → PropagationPath) (l₁ l₂ : Fin N_p) :
    angleRotMat A G paths l₁ l₂ = if l₁ = l₂ then
      (Real.tan (2 * Real.pi * G.baseFreq * A.vertSpacing *
        Real.cos (paths l₁).elevation / G.lightSpeed / 2) : ℂ) else 0 := by
  rw [angleRotMat_def]; simp [Matrix.diagonal_apply]

private theorem angleSubmat_apply (A : CylindricalArray) (G : OfdmGrid) {M N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    (pq : Fin N_B × Fin (2 * P + 1)) (l : Fin N_p) :
    (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths) pq l =
      (∑ m : Fin M, delayPhaseMat G paths m l) * refSteeringMat A G P η paths pq l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (Finset.sum_mul _ _ _).symm
  simpa only [angleSelMat_apply, spaceTimeResponseMat_apply, ite_mul, one_mul, zero_mul,
    Finset.mem_univ, ite_true] using Finset.sum_ite_eq Finset.univ pq fun x ↦
      delayPhaseMat G paths m l * refSteeringMat A G P η paths x l

private theorem vertSubmat_apply (A : CylindricalArray) (G : OfdmGrid) {M N_B N_p : ℕ}
    (P : ℕ) (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    (u : Fin N_B) (l : Fin N_p) :
    (vertSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths)) u l =
      ((∑ m : Fin M, delayPhaseMat G paths m l) *
        (∑ p : Fin (2 * P + 1), horizTransformedSteering A.numHorizAntennas P G.baseFreq
          A.radius G.lightSpeed (paths l).azimuth (paths l).elevation p)) *
      vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
        (paths l).elevation u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ p : Fin (2 * P + 1), (∑ u' : Fin N_B, vertSelMat N_B P u (u', p) *
      (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths) (u', p) l) =
      (∑ m : Fin M, delayPhaseMat G paths m l) * refSteeringMat A G P η paths (u, p) l :=
    fun p ↦ by simpa only [vertSelMat_apply, angleSubmat_apply, ite_mul, one_mul, zero_mul,
      Finset.mem_univ, ite_true] using Finset.sum_ite_eq Finset.univ u fun u' ↦
        (∑ m, delayPhaseMat G paths m l) * refSteeringMat A G P η paths (u', p) l
  simp_rw [hrow, refSteeringMat_apply, ← Finset.mul_sum]; ring

private theorem mul_col_factor {m n k : Type*} [Fintype n] (F : Matrix m n ℂ)
    (M : Matrix n k ℂ) (l : k) (c : ℂ) (v : n → ℂ) (hM : ∀ u, M u l = c * v u) (i : m) :
    (F * M) i l = c * (F *ᵥ v) i := by
  simp only [Matrix.mul_apply, hM, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Elevation ESPRIT matrix pencil identity `F₀ * U_V * Θ_V = F₁ * U_V` (eq. (919)). -/
theorem pencilF0_mul_vertSubmat_mul_angleRotMat (A : CylindricalArray) (G : OfdmGrid)
    {M N_B N_p : ℕ} (P : ℕ) (η : Fin N_B → Fin A.numVertLayers)
    (paths : Fin N_p → PropagationPath)
    (hcos : ∀ l : Fin N_p, Real.cos (vertBeamPhaseAngle G.baseFreq A.vertSpacing G.lightSpeed
      (paths l).elevation / 2) ≠ 0) :
    pencilF0 A.numVertLayers η *
        (vertSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
          spaceTimeResponseMat A G M P η paths)) *
        angleRotMat A G paths =
      pencilF1 A.numVertLayers η *
        (vertSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
          spaceTimeResponseMat A G M P η paths)) := by
  ext ut l
  have htan := congr_fun (tan_smul_pencilF0_mulVec_vertTransformedSteering A.numVertLayers η
    G.baseFreq A.vertSpacing G.lightSpeed (paths l).elevation (hcos l)) ut
  simp only [Pi.smul_apply, Complex.real_smul] at htan
  rw [angleRotMat_def, Matrix.mul_diagonal,
    mul_col_factor (pencilF0 _ _) _ l _ _ (fun u ↦ vertSubmat_apply A G P η paths u l),
    mul_col_factor (pencilF1 _ _) _ l _ _ (fun u ↦ vertSubmat_apply A G P η paths u l),
    mul_assoc, mul_comm ((pencilF0 _ _ *ᵥ _) ut), htan]

/-- Signal-subspace elevation ESPRIT pencil `F₀ * E_V * Ψ_V = F₁ * E_V` (eq. (932)). -/
theorem signalSubspace_angle_pencil (A : CylindricalArray) (G : OfdmGrid)
    {M N_B N_p : ℕ} (P : ℕ) (η : Fin N_B → Fin A.numVertLayers)
    (paths : Fin N_p → PropagationPath)
    {E_s : Matrix (Fin M × (Fin N_B × Fin (2 * P + 1))) (Fin N_p) ℂ}
    {T : Matrix (Fin N_p) (Fin N_p) ℂ}
    (hT : IsUnit T) (hEs : E_s = spaceTimeResponseMat A G M P η paths * T)
    (hcos : ∀ l : Fin N_p, Real.cos (vertBeamPhaseAngle G.baseFreq A.vertSpacing G.lightSpeed
      (paths l).elevation / 2) ≠ 0) :
    pencilF0 A.numVertLayers η *
        (vertSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) * E_s)) *
        (T⁻¹ * angleRotMat A G paths * T) =
      pencilF1 A.numVertLayers η *
        (vertSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) * E_s)) := by
  have hTTinv := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hUV := pencilF0_mul_vertSubmat_mul_angleRotMat A G (M := M) P η paths hcos
  rw [hEs]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T, hTTinv, Matrix.one_mul,
    ← Matrix.mul_assoc (angleSelMat M (Fin N_B × Fin (2 * P + 1))),
    ← Matrix.mul_assoc (vertSelMat N_B P), ← Matrix.mul_assoc (pencilF0 A.numVertLayers η),
    ← Matrix.mul_assoc (pencilF0 A.numVertLayers η * _), hUV]
  simp only [Matrix.mul_assoc]

/-- Elevation recovery from `tan(π f₀ h cos θ / c)` (repaired eq. (939) restoring `c`). -/
theorem elevation_recovery_of_eigenvalue {f₀ h c θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hbound : |Real.pi * f₀ * h / c| < Real.pi / 2)
    (hf₀ : 0 < f₀) (hh : 0 < h) (hc : 0 < c) :
    Real.arccos (c * Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) /
      (Real.pi * f₀ * h)) = θ := by
  have hlt := abs_lt.mp <| by
    rw [show |Real.pi * f₀ * h * Real.cos θ / c| = |Real.pi * f₀ * h / c| * |Real.cos θ| by
      rw [← abs_mul]; congr 1; ring]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)) hbound
  rw [Real.arctan_tan hlt.1 hlt.2, show c * (Real.pi * f₀ * h * Real.cos θ / c) /
    (Real.pi * f₀ * h) = Real.cos θ by
      have hc0 : c ≠ 0 := hc.ne'; have hden : Real.pi * f₀ * h ≠ 0 := by positivity
      field_simp [hc0, hden]]
  exact Real.arccos_cos hθ.1 hθ.2

/-- Horizontal selection matrix `J_{HA} = [I_{2P+1}, 0]` selecting `u = 0` (eq. (952)). -/
def horizSelMat (N_B P : ℕ) [NeZero N_B] :
    Matrix (Fin (2 * P + 1)) (Fin N_B × Fin (2 * P + 1)) ℂ :=
  Matrix.of fun p q ↦ if q.1 = 0 ∧ q.2 = p then 1 else 0
theorem horizSelMat_def (N_B P : ℕ) [NeZero N_B] :
    horizSelMat N_B P = Matrix.of fun p q ↦ if q.1 = 0 ∧ q.2 = p then 1 else 0 := by rfl
@[simp] theorem horizSelMat_apply (N_B P : ℕ) [NeZero N_B] (p : Fin (2 * P + 1))
    (q : Fin N_B × Fin (2 * P + 1)) :
    horizSelMat N_B P p q = if q.1 = 0 ∧ q.2 = p then 1 else 0 := by rfl

private theorem horizSubmat_col (A : CylindricalArray) (G : OfdmGrid) {M N_B N_p : ℕ}
    [NeZero N_B] (P : ℕ) (η : Fin N_B → Fin A.numVertLayers)
    (paths : Fin N_p → PropagationPath) (p : Fin (2 * P + 1)) (l : Fin N_p) :
    (horizSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths)) p l =
      ((∑ m : Fin M, delayPhaseMat G paths m l) *
        vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
          (paths l).elevation 0) *
      horizTransformedSteering A.numHorizAntennas P G.baseFreq A.radius G.lightSpeed
        (paths l).azimuth (paths l).elevation p := by
  rw [Matrix.mul_apply, mul_assoc, ← refSteeringMat_apply A G P η paths (0, p) l]
  simpa only [horizSelMat_apply, angleSubmat_apply, ite_mul, one_mul, zero_mul, Prod.ext_iff,
    Finset.mem_univ, ite_true] using Finset.sum_ite_eq' Finset.univ ((0 : Fin N_B), p) fun x ↦
      (∑ m, delayPhaseMat G paths m l) * refSteeringMat A G P η paths x l

/-- Horizontal MUSIC nullspace orthogonality `E_{n,H}ᴴ *ᵥ ã_{H,0}(φ_l, θ_l) = 0` (eq. (964)). -/
theorem music_nullspace_orthogonality (A : CylindricalArray) (G : OfdmGrid)
    {M N_B N_p : ℕ} {r : Type*} [NeZero N_B] (P : ℕ)
    (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    (E_nH : Matrix (Fin (2 * P + 1)) r ℂ) (l : Fin N_p)
    (hNull : E_nHᴴ * (horizSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
      spaceTimeResponseMat A G M P η paths)) = 0)
    (hdelay : (∑ m : Fin M, delayPhaseMat G paths m l) ≠ 0)
    (hvert : vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
      (paths l).elevation 0 ≠ 0) :
    E_nHᴴ *ᵥ horizTransformedSteering A.numHorizAntennas P G.baseFreq A.radius G.lightSpeed
      (paths l).azimuth (paths l).elevation = 0 := by
  ext i; have hi := congr_fun (congr_fun hNull i) l
  rw [Matrix.zero_apply,
    mul_col_factor E_nHᴴ _ l _ _ (fun p ↦ horizSubmat_col A G P η paths p l)] at hi
  exact (mul_eq_zero.mp hi).resolve_left (mul_ne_zero hdelay hvert)

/-- Covariance-EVD to horizontal MUSIC nullspace orthogonality for non-cancelling paths. -/
theorem music_nullspace_orthogonality_of_cov (A : CylindricalArray) (G : OfdmGrid)
    {M N_B N_p : ℕ} {r : Type*} [NeZero N_B] [Fintype r] (P : ℕ)
    (η : Fin N_B → Fin A.numVertLayers) (paths : Fin N_p → PropagationPath)
    {Λ_H : Matrix (Fin N_p) (Fin N_p) ℂ} {E_sH : Matrix (Fin (2 * P + 1)) (Fin N_p) ℂ}
    {E_nH : Matrix (Fin (2 * P + 1)) r ℂ} {Sigma_sH : Matrix (Fin N_p) (Fin N_p) ℂ} {σ_n : ℝ}
    (hR : let U_H := horizSelMat N_B P * (angleSelMat M (Fin N_B × Fin (2 * P + 1)) *
        spaceTimeResponseMat A G M P η paths)
      U_H * Λ_H * U_Hᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • 1 =
        E_sH * Sigma_sH * E_sHᴴ + ((σ_n ^ 2 : ℝ) : ℂ) • (E_nH * E_nHᴴ))
    (hComplete : E_sH * E_sHᴴ + E_nH * E_nHᴴ = 1) (hOrth : E_sHᴴ * E_nH = 0)
    (hΛ : Λ_H.PosDef) (l : Fin N_p) (hdelay : (∑ m : Fin M, delayPhaseMat G paths m l) ≠ 0)
    (hvert : vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed
      (paths l).elevation 0 ≠ 0) :
    E_nHᴴ *ᵥ horizTransformedSteering A.numHorizAntennas P G.baseFreq A.radius G.lightSpeed
      (paths l).azimuth (paths l).elevation = 0 :=
  music_nullspace_orthogonality A G P η paths E_nH l
    (noiseSubspace_conjTranspose_mul_eq_zero hR hComplete hOrth hΛ) hdelay hvert

end Papers.arxiv_2102_10746
