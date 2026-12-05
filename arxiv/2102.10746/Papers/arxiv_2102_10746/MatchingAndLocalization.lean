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

public import Papers.arxiv_2102_10746.MDSIAndESPRIT
public import Papers.arxiv_2102_10746.HorizontalQDFT
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation

/-!
# Multipath Parameter Matching, 3D Ray Localization, and Joint UCyA Witness

Sections IV.B and IV.C of Lin et al., `arXiv:2102.10746v1`, under standard Lean axioms:
Sylvester-operator vectorization and Moore–Penrose minimum-Frobenius-norm parameter matching
(`sylvesterPerturbation`, `sylvester_matching_vec_iff`,
`sylvester_matching_commutes_of_exact_pinv`, `pinv_min_l2Norm_of_mulVec_eq`), 3D ray direction,
known-offset positioning, two-path intersection uniqueness, and noisy projection loss
(`aoaDirectionVector`, `knownOffsetPosition`, `twoPathRay_unique_intersection`,
`twoPathProjectionLoss`), together with a non-degenerate joint UCyA domain witness
(`ucya_joint_witness`).
-/

public section

namespace Papers.arxiv_2102_10746

open Matrix
open scoped Kronecker ComplexOrder

/-! ### 1. Sylvester Parameter Matching and Minimum-Norm Pseudoinverse (Section IV.B) -/

/-- Matrix-vectorization identity `(Ψ_Vᵀ ⊕ (-Ψ_V)) *ᵥ vec(P_D) = vec(P_D * Ψ_V - Ψ_V * P_D)`. -/
theorem sylvester_matching_vec_eq {N_p : ℕ} (Ψ_V P_D : Matrix (Fin N_p) (Fin N_p) ℂ) :
    Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V) *ᵥ P_D.vec = (P_D * Ψ_V - Ψ_V * P_D).vec := by
  rw [← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec (-Ψ_V) Ψ_Vᵀ P_D,
    Matrix.transpose_transpose, Matrix.neg_mul, add_comm, ← sub_eq_add_neg]

/-- Equivalence between the vectorized Kronecker-sum matching equation (eq. (1045)) and the
Sylvester matrix equation `P_D * Ψ_V - Ψ_V * P_D = Ψ_V * Ψ_D - Ψ_D * Ψ_V`. -/
theorem sylvester_matching_vec_iff {N_p : ℕ} (Ψ_D Ψ_V P_D : Matrix (Fin N_p) (Fin N_p) ℂ) :
    Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V) *ᵥ P_D.vec = (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec ↔
      P_D * Ψ_V - Ψ_V * P_D = Ψ_V * Ψ_D - Ψ_D * Ψ_V := by
  rw [sylvester_matching_vec_eq, Matrix.vec_inj]

/-- Equivalence between the Sylvester matching equation and exact commutation
`(Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D)` (eq. (1023) at `P_V = 0`). -/
theorem sylvester_matching_commutes_iff {N_p : ℕ}
    (Ψ_D Ψ_V P_D : Matrix (Fin N_p) (Fin N_p) ℂ) :
    P_D * Ψ_V - Ψ_V * P_D = Ψ_V * Ψ_D - Ψ_D * Ψ_V ↔
      (Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D) := by
  rw [Matrix.add_mul, Matrix.mul_add]
  constructor <;> intro h
  · rw [← sub_add_cancel (Ψ_D * Ψ_V + P_D * Ψ_V) (Ψ_V * P_D),
      show Ψ_D * Ψ_V + P_D * Ψ_V - Ψ_V * P_D = Ψ_D * Ψ_V + (P_D * Ψ_V - Ψ_V * P_D) by abel, h]
    abel
  · rw [show P_D * Ψ_V - Ψ_V * P_D =
      (Ψ_D * Ψ_V + P_D * Ψ_V) - Ψ_D * Ψ_V - Ψ_V * P_D by abel, h]; abel

/-- Vectorized matching equation is equivalent to `(Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D)`. -/
theorem sylvester_matching_vec_iff_commutes {N_p : ℕ}
    (Ψ_D Ψ_V P_D : Matrix (Fin N_p) (Fin N_p) ℂ) :
    Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V) *ᵥ P_D.vec = (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec ↔
      (Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D) :=
  (sylvester_matching_vec_iff Ψ_D Ψ_V P_D).trans (sylvester_matching_commutes_iff Ψ_D Ψ_V P_D)

/-- Minimum-norm Moore–Penrose Sylvester perturbation `P_D` unvectorizing
`(Ψ_Vᵀ ⊕ (-Ψ_V))† *ᵥ vec(Ψ_V * Ψ_D - Ψ_D * Ψ_V)` (eq. (1045)). -/
noncomputable def sylvesterPerturbation {N_p : ℕ}
    (Ψ_D Ψ_V : Matrix (Fin N_p) (Fin N_p) ℂ) : Matrix (Fin N_p) (Fin N_p) ℂ :=
  (Matrix.vecLinearEquiv ℂ (Fin N_p) (Fin N_p)).symm
    ((Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V)).pinv *ᵥ (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec)
theorem sylvesterPerturbation_def {N_p : ℕ} (Ψ_D Ψ_V : Matrix (Fin N_p) (Fin N_p) ℂ) :
    sylvesterPerturbation Ψ_D Ψ_V =
      (Matrix.vecLinearEquiv ℂ (Fin N_p) (Fin N_p)).symm
        ((Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V)).pinv *ᵥ (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec) := by rfl
@[simp] theorem sylvesterPerturbation_apply {N_p : ℕ}
    (Ψ_D Ψ_V : Matrix (Fin N_p) (Fin N_p) ℂ) (i j : Fin N_p) :
    sylvesterPerturbation Ψ_D Ψ_V i j =
      ((Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V)).pinv *ᵥ (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec) (j, i) := by
  rw [sylvesterPerturbation_def, Matrix.vecLinearEquiv_symm_apply]
theorem sylvesterPerturbation_vec {N_p : ℕ} (Ψ_D Ψ_V : Matrix (Fin N_p) (Fin N_p) ℂ) :
    (sylvesterPerturbation Ψ_D Ψ_V).vec =
      (Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V)).pinv *ᵥ (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec := by
  rw [sylvesterPerturbation_def, ← Matrix.coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]

/-- If `vec(Ψ_V * Ψ_D - Ψ_D * Ψ_V)` lies in the column space of `K := Ψ_Vᵀ ⊕ (-Ψ_V)`, then
`sylvesterPerturbation Ψ_D Ψ_V` solves `(Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D)`. -/
theorem sylvester_matching_commutes_of_exact_pinv {N_p : ℕ}
    (Ψ_D Ψ_V : Matrix (Fin N_p) (Fin N_p) ℂ)
    (hcol : (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec ∈
      LinearMap.range (Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V)).mulVecLin) :
    (Ψ_D + sylvesterPerturbation Ψ_D Ψ_V) * Ψ_V =
      Ψ_V * (Ψ_D + sylvesterPerturbation Ψ_D Ψ_V) := by
  obtain ⟨x, hx⟩ := hcol
  have hsol : Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V) *ᵥ (sylvesterPerturbation Ψ_D Ψ_V).vec =
      (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec := by
    rw [sylvesterPerturbation_vec, ← show Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V) *ᵥ x =
      (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec from hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_pinv_mul_self]
  exact (sylvester_matching_vec_iff_commutes Ψ_D Ψ_V _).mp hsol

/-- **Moore–Penrose minimum `ℓ²` norm property**: for any consistent linear system `K *ᵥ x = b`,
`K.pinv *ᵥ b` solves `K *ᵥ (K.pinv *ᵥ b) = b` and attains minimal squared Euclidean norm. -/
theorem pinv_min_l2Norm_of_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (K : Matrix m n ℂ) (x : n → ℂ) (b : m → ℂ) (hx : K *ᵥ x = b) :
    K *ᵥ (K.pinv *ᵥ b) = b ∧
      ∑ j : n, ‖(K.pinv *ᵥ b) j‖ ^ 2 ≤ ∑ j : n, ‖x j‖ ^ 2 := by
  refine ⟨by rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self], ?_⟩
  let x₀ : n → ℂ := K.pinv *ᵥ b
  let d : n → ℂ := x - x₀
  have hx₀ : x₀ = (K.pinv * K) *ᵥ x := by dsimp [x₀]; rw [← hx, Matrix.mulVec_mulVec]
  have hP_herm : (K.pinv * K)ᴴ = K.pinv * K := (Matrix.isHermitian_pinv_mul K).eq
  have hP_idem : (K.pinv * K) * (K.pinv * K) = K.pinv * K := by
    rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have hdot : star x₀ ⬝ᵥ x = star x₀ ⬝ᵥ x₀ := by
    have hL : star x₀ ⬝ᵥ x = star x ⬝ᵥ ((K.pinv * K) *ᵥ x) := by
      rw [hx₀, Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec]
    have hR : star x₀ ⬝ᵥ x₀ = star x ⬝ᵥ ((K.pinv * K) *ᵥ x) := by
      rw [hx₀, Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hP_idem]
    exact hL.trans hR.symm
  have horth : ∑ j : n, star (x₀ j) * d j = 0 := by
    change star x₀ ⬝ᵥ d = 0; dsimp [d]; rw [dotProduct_sub, hdot, sub_self]
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have hpythC : ∑ j : n, ((‖x j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : n, ((‖x₀ j‖ ^ 2 : ℝ) : ℂ) + ∑ j : n, ((‖d j‖ ^ 2 : ℝ) : ℂ) := by
    have hexpand : ∀ j : n, ((‖x j‖ ^ 2 : ℝ) : ℂ) = ((‖x₀ j‖ ^ 2 : ℝ) : ℂ) +
        ((‖d j‖ ^ 2 : ℝ) : ℂ) + (star (x₀ j) * d j + star (star (x₀ j) * d j)) := fun j ↦ by
      rw [hnormSq, hnormSq, hnormSq, show x j = x₀ j + d j by simp [d], star_add, star_mul,
        star_star]; ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    rw [horth, show ∑ j : n, star (star (x₀ j) * d j) = 0 by rw [← star_sum, horth, star_zero],
      add_zero, add_zero]
  have hpyth : ∑ j : n, ‖x j‖ ^ 2 = ∑ j : n, ‖x₀ j‖ ^ 2 + ∑ j : n, ‖d j‖ ^ 2 := by
    simpa only [Complex.add_re, Complex.re_sum, Complex.ofReal_re] using
      congr_arg Complex.re hpythC
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖d j‖]

/-- Corollary of `pinv_min_l2Norm_of_mulVec_eq` for eq. (1045): for any perturbation `P₀` solving
`(Ψ_D + P₀) * Ψ_V = Ψ_V * (Ψ_D + P₀)`, `sylvesterPerturbation Ψ_D Ψ_V` also solves it with
Frobenius norm at most that of `P₀`. -/
theorem sylvester_matching_min_frob_of_solution {N_p : ℕ}
    (Ψ_D Ψ_V P₀ : Matrix (Fin N_p) (Fin N_p) ℂ)
    (hP₀ : (Ψ_D + P₀) * Ψ_V = Ψ_V * (Ψ_D + P₀)) :
    (Ψ_D + sylvesterPerturbation Ψ_D Ψ_V) * Ψ_V =
      Ψ_V * (Ψ_D + sylvesterPerturbation Ψ_D Ψ_V) ∧
      ∑ i : Fin N_p, ∑ j : Fin N_p, ‖sylvesterPerturbation Ψ_D Ψ_V i j‖ ^ 2 ≤
        ∑ i : Fin N_p, ∑ j : Fin N_p, ‖P₀ i j‖ ^ 2 := by
  obtain ⟨hsol, hnorm⟩ := pinv_min_l2Norm_of_mulVec_eq (Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V))
    P₀.vec (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec
    ((sylvester_matching_vec_iff_commutes Ψ_D Ψ_V P₀).mpr hP₀)
  rw [← sylvesterPerturbation_vec] at hsol hnorm
  have hsum : ∀ A : Matrix (Fin N_p) (Fin N_p) ℂ,
      ∑ ij : Fin N_p × Fin N_p, ‖A.vec ij‖ ^ 2 = ∑ i : Fin N_p, ∑ j : Fin N_p, ‖A i j‖ ^ 2 :=
    fun A ↦ by rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  exact ⟨(sylvester_matching_vec_iff_commutes Ψ_D Ψ_V _).mp hsol, by rwa [hsum, hsum] at hnorm⟩

/-! ### 2. Half-Wavelength Elevation Recovery and 3D Ray Localization (Section IV.C) -/

/-- Exact elevation recovery from `tan(π f₀ h cos θ / c)` for interior elevations `θ ∈ (0, π)`
including exact half-wavelength array spacing `|π f₀ h / c| ≤ π / 2` (repaired eq. (939)). -/
theorem elevation_recovery_of_eigenvalue_Ioo {f₀ h c θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hbound : |Real.pi * f₀ * h / c| ≤ Real.pi / 2)
    (hf₀ : 0 < f₀) (hh : 0 < h) (hc : 0 < c) :
    Real.arccos (c * Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) /
      (Real.pi * f₀ * h)) = θ := by
  have hcos_lt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hcos_gt : -1 < Real.cos θ := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
      ⟨Real.pi_nonneg, le_rfl⟩ hθ.2
  have hlt := abs_lt.mp <| by
    rw [show |Real.pi * f₀ * h * Real.cos θ / c| = |Real.pi * f₀ * h / c| * |Real.cos θ| by
      rw [← abs_mul]; congr 1; ring]
    exact (mul_lt_mul_of_pos_left (abs_lt.mpr ⟨hcos_gt, hcos_lt⟩)
      (abs_pos.mpr (by positivity))).trans_le (by simpa using hbound)
  rw [Real.arctan_tan hlt.1 hlt.2, show c * (Real.pi * f₀ * h * Real.cos θ / c) /
      (Real.pi * f₀ * h) = Real.cos θ by
    field_simp [hc.ne', (by positivity : Real.pi * f₀ * h ≠ 0)]]
  exact Real.arccos_cos hθ.1.le hθ.2.le

/-- Unit 3D AOA direction vector `d(φ, θ) = (sin θ cos φ, sin θ sin φ, cos θ)` (Section IV.C). -/
noncomputable def aoaDirectionVector (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
theorem aoaDirectionVector_def :
    aoaDirectionVector = fun φ θ ↦
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by rfl
@[simp] theorem aoaDirectionVector_apply (φ θ : ℝ) (i : Fin 3) :
    aoaDirectionVector φ θ i =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] i := by
  rw [aoaDirectionVector_def]

/-- Every `aoaDirectionVector φ θ` has Euclidean norm `1`. -/
theorem norm_aoaDirectionVector (φ θ : ℝ) : ‖aoaDirectionVector φ θ‖ = 1 := by
  have hsq : ‖aoaDirectionVector φ θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [aoaDirectionVector_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + (Real.cos θ) ^ 2
        = (Real.sin θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) + (Real.cos θ) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (aoaDirectionVector φ θ)]

/-- Single-path 3D MS position estimate when the clock offset `τ_of` is known (Section IV.C). -/
noncomputable def knownOffsetPosition (p_BS : EuclideanSpace ℝ (Fin 3))
    (c τ τ_of φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p_BS + (c * (τ - τ_of)) • aoaDirectionVector φ θ
theorem knownOffsetPosition_def :
    knownOffsetPosition = fun p_BS c τ τ_of φ θ ↦
      p_BS + (c * (τ - τ_of)) • aoaDirectionVector φ θ := by rfl
@[simp] theorem knownOffsetPosition_apply (p_BS : EuclideanSpace ℝ (Fin 3))
    (c τ τ_of φ θ : ℝ) :
    knownOffsetPosition p_BS c τ τ_of φ θ =
      p_BS + (c * (τ - τ_of)) • aoaDirectionVector φ θ := by rfl

/-- Distance from `p_BS` to `knownOffsetPosition` equals `c * (τ - τ_of)` for `0 ≤ c` and
`τ_of ≤ τ`. -/
theorem dist_knownOffsetPosition (p_BS : EuclideanSpace ℝ (Fin 3)) {c τ τ_of : ℝ}
    (hc : 0 ≤ c) (hτ : τ_of ≤ τ) (φ θ : ℝ) :
    dist (knownOffsetPosition p_BS c τ τ_of φ θ) p_BS = c * (τ - τ_of) := by
  rw [knownOffsetPosition_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
    norm_aoaDirectionVector, mul_one, Real.norm_of_nonneg (mul_nonneg hc (sub_nonneg.mpr hτ))]

/-- **Two-path ray intersection uniqueness** (Section IV.C): if `d₁, d₂` are non-collinear with
`d₂ ≠ 0` and two rays `p₁ + s • d₁`, `p₂ + t • d₂` intersect at `(s₁, t₁)`, then `(s₁, t₁)` is
the unique intersection parameter pair. -/
theorem twoPathRay_unique_intersection {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p₁ p₂ d₁ d₂ : V} (hd₂ : d₂ ≠ 0) (hnc : ¬ ∃ α : ℝ, d₁ = α • d₂)
    {s₁ t₁ s' t' : ℝ}
    (h₁ : p₁ + s₁ • d₁ = p₂ + t₁ • d₂) (h₂ : p₁ + s' • d₁ = p₂ + t' • d₂) :
    s' = s₁ ∧ t' = t₁ := by
  have hdiff : (s' - s₁) • d₁ = (t' - t₁) • d₂ := by
    have hsub := congrArg₂ (· - ·) h₂ h₁
    rwa [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul] at hsub
  have hs : s' - s₁ = 0 := by
    by_contra hs0
    refine hnc ⟨(t' - t₁) / (s' - s₁), ?_⟩
    rw [← one_smul ℝ d₁, ← inv_mul_cancel₀ hs0, mul_smul, hdiff, smul_smul, div_eq_inv_mul]
  have ht : t' - t₁ = 0 := by
    rw [hs, zero_smul] at hdiff; exact (smul_eq_zero.mp hdiff.symm).resolve_right hd₂
  exact ⟨sub_eq_zero.mp hs, sub_eq_zero.mp ht⟩

/-- Specialization of `twoPathRay_unique_intersection` to non-antipodal unit directions. -/
theorem twoPathRay_unique_intersection_of_unit {p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hn₁ : ‖d₁‖ = 1) (hn₂ : ‖d₂‖ = 1) (hne : d₁ ≠ d₂) (hneg : d₁ ≠ -d₂)
    {s₁ t₁ s' t' : ℝ}
    (h₁ : p₁ + s₁ • d₁ = p₂ + t₁ • d₂) (h₂ : p₁ + s' • d₁ = p₂ + t' • d₂) :
    s' = s₁ ∧ t' = t₁ := by
  have hd₂ : d₂ ≠ 0 := fun h ↦ by simp [h] at hn₂
  refine twoPathRay_unique_intersection hd₂ ?_ h₁ h₂
  rintro ⟨α, rfl⟩
  have hnorm : |α| = 1 := by simpa [norm_smul, hn₂] using hn₁
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with rfl | rfl
  · exact hne (one_smul ℝ d₂)
  · exact hneg (neg_one_smul ℝ d₂)

/-- Noisy two-path projection objective minimizing squared distances to the two rays plus the
weighted delay-difference residual (Section IV.C). -/
noncomputable def twoPathProjectionLoss (p₁ p₂ d₁ d₂ q : EuclideanSpace ℝ (Fin 3))
    (c Δτ w s₁ s₂ : ℝ) : ℝ :=
  ‖q - (p₁ + s₁ • d₁)‖ ^ 2 + ‖q - (p₂ + s₂ • d₂)‖ ^ 2 + w * ((s₁ - s₂) - c * Δτ) ^ 2
theorem twoPathProjectionLoss_def :
    twoPathProjectionLoss = fun p₁ p₂ d₁ d₂ q c Δτ w s₁ s₂ ↦
      ‖q - (p₁ + s₁ • d₁)‖ ^ 2 + ‖q - (p₂ + s₂ • d₂)‖ ^ 2 + w * ((s₁ - s₂) - c * Δτ) ^ 2 := by rfl
@[simp] theorem twoPathProjectionLoss_apply (p₁ p₂ d₁ d₂ q : EuclideanSpace ℝ (Fin 3))
    (c Δτ w s₁ s₂ : ℝ) :
    twoPathProjectionLoss p₁ p₂ d₁ d₂ q c Δτ w s₁ s₂ =
      ‖q - (p₁ + s₁ • d₁)‖ ^ 2 + ‖q - (p₂ + s₂ • d₂)‖ ^ 2 +
        w * ((s₁ - s₂) - c * Δτ) ^ 2 := by rfl

/-- Nonnegativity of `twoPathProjectionLoss` for nonnegative weight `0 ≤ w`. -/
theorem twoPathProjectionLoss_nonneg (p₁ p₂ d₁ d₂ q : EuclideanSpace ℝ (Fin 3))
    (c Δτ : ℝ) {w : ℝ} (hw : 0 ≤ w) (s₁ s₂ : ℝ) :
    0 ≤ twoPathProjectionLoss p₁ p₂ d₁ d₂ q c Δτ w s₁ s₂ := by
  rw [twoPathProjectionLoss_apply]; positivity

/-- For strictly positive weight `0 < w`, `twoPathProjectionLoss` vanishes if and only if `q`
lies on both rays with path-length difference `s₁ - s₂ = c * Δτ`. -/
theorem twoPathProjectionLoss_eq_zero_iff (p₁ p₂ d₁ d₂ q : EuclideanSpace ℝ (Fin 3))
    (c Δτ : ℝ) {w : ℝ} (hw : 0 < w) (s₁ s₂ : ℝ) :
    twoPathProjectionLoss p₁ p₂ d₁ d₂ q c Δτ w s₁ s₂ = 0 ↔
      q = p₁ + s₁ • d₁ ∧ q = p₂ + s₂ • d₂ ∧ s₁ - s₂ = c * Δτ := by
  rw [twoPathProjectionLoss_apply]
  have h1 : 0 ≤ ‖q - (p₁ + s₁ • d₁)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖q - (p₂ + s₂ • d₂)‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ w * ((s₁ - s₂) - c * Δτ) ^ 2 := mul_nonneg hw.le (sq_nonneg _)
  constructor
  · intro hz
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hw.ne'))⟩
  · rintro ⟨rfl, hq2, hτ⟩; simp [hq2, hτ]

/-! ### 3. Joint Non-Vacuous Domain Witness -/

private noncomputable abbrev witnessArray : CylindricalArray :=
  ⟨4, 8, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private noncomputable abbrev witnessGrid : OfdmGrid :=
  ⟨3, 1, 1 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def witnessEta : Fin 2 → Fin 4 := ![0, 1]
private noncomputable def witnessPaths : Fin 2 → PropagationPath :=
  ![⟨1, 2, 0, Real.pi / 3⟩, ⟨2, 1, Real.pi / 2, Real.pi / 2⟩]
private noncomputable def witnessSignal : Fin 4 × Fin 8 → ℂ := fun p ↦
  (8 : ℂ)⁻¹ * (3 * vertDftMat 4 p.1 0 + 2 * vertDftMat 4 p.1 1 +
    vertDftMat 4 p.1 2 + vertDftMat 4 p.1 3)
private noncomputable def witnessT : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
private noncomputable def witnessTInv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![0, 1]]
private noncomputable def witnessPD : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
private noncomputable def witnessP1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
private noncomputable def witnessP2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt 3, -1, 1]
private noncomputable def witnessQ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt 3, 0, 1]

private theorem witness_step1Output_eq (i : Fin 4) :
    step1Output 4 8 witnessSignal (i, 0) = (![(6 : ℂ), 4, 2, 2] i) := by
  rw [step1Output_apply]
  have hinner : ∀ n_V : Fin 4, ∑ _n_H : Fin 8, witnessSignal (n_V, _n_H) =
      3 * vertDftMat 4 n_V 0 + 2 * vertDftMat 4 n_V 1 +
        vertDftMat 4 n_V 2 + vertDftMat 4 n_V 3 := fun n_V ↦ by
    simp [witnessSignal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hscale : ∀ (c : ℂ) (j : Fin 4),
      ∑ n_V : Fin 4, star (vertDftMat 4 n_V i) * (c * vertDftMat 4 n_V j) =
        c * if i = j then (4 : ℂ) else 0 := fun c j ↦ by
    have h := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j)
      (vertDftMat_conjTranspose_mul_self (by norm_num : 0 < 4))
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congr_arg (c * ·) h
  have hsqrt4 : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h1 : ∀ j : Fin 4, ∑ n_V : Fin 4, star (vertDftMat 4 n_V i) * vertDftMat 4 n_V j =
      if i = j then (4 : ℂ) else 0 := fun j ↦ by simpa using hscale 1 j
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  rw [hscale 3 0, hscale 2 1, h1 2, h1 3, hsqrt4]; fin_cases i <;> norm_num

private theorem witness_step1BeamPower_eq (i : Fin 4) :
    step1BeamPower 4 8 witnessSignal i = (![(36 : ℝ), 16, 4, 4] i) := by
  rw [step1BeamPower_apply, witness_step1Output_eq]; fin_cases i <;> norm_num

private theorem witness_greedy_card :
    (greedyBeamSelect (step1BeamPower 4 8 witnessSignal) (4 / 5)).card = 2 := by
  set σ := step1BeamPower 4 8 witnessSignal
  have hnonneg : ∀ i, 0 ≤ σ i := step1BeamPower_nonneg 4 8 witnessSignal
  have hsum : ∑ i : Fin 4, σ i = 60 := by
    rw [Fin.sum_univ_four]; simp only [σ, witness_step1BeamPower_eq]; norm_num
  have hthresh := greedyBeamSelect_threshold σ (4 / 5) hnonneg (by norm_num)
  have hT_sum : (4 / 5 : ℝ) * ∑ i : Fin 4, σ i ≤ ∑ i ∈ ({0, 1} : Finset (Fin 4)), σ i := by
    rw [hsum, Finset.sum_pair (by decide)]; simp only [σ, witness_step1BeamPower_eq]; norm_num
  have hle : (greedyBeamSelect σ (4 / 5)).card ≤ 2 :=
    (greedyBeamSelect_minimal_card σ (4 / 5) hnonneg hT_sum).trans_eq
      (Finset.card_pair (by decide))
  have hge : 2 ≤ (greedyBeamSelect σ (4 / 5)).card := by
    by_contra hlt
    rcases (by omega : (greedyBeamSelect σ (4 / 5)).card = 0 ∨
        (greedyBeamSelect σ (4 / 5)).card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, hsum] at hthresh; norm_num at hthresh
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      rw [ha, Finset.sum_singleton, hsum] at hthresh
      dsimp [σ] at hthresh; rw [witness_step1BeamPower_eq] at hthresh
      fin_cases a <;> norm_num at hthresh
  omega

private theorem witnessEta_inj : Function.Injective witnessEta := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private theorem witnessT_isUnit : IsUnit witnessT := by
  refine ⟨⟨witnessT, witnessTInv, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessT, witnessTInv, Matrix.mul_apply]

private theorem witness_angleRotMat_eq :
    angleRotMat witnessArray witnessGrid witnessPaths = Matrix.diagonal ![1, 0] := by
  ext i j; fin_cases i <;> fin_cases j
  · rw [angleRotMat_apply]; simp only [ite_true]; dsimp [witnessPaths]
    rw [Real.cos_pi_div_three,
      show 2 * Real.pi * 1 * (1 / 2 : ℝ) * (1 / 2) / 1 / 2 = Real.pi / 4 by ring,
      Real.tan_pi_div_four]; simp
  · simp [angleRotMat_apply]
  · simp [angleRotMat_apply]
  · rw [angleRotMat_apply]; simp only [ite_true]; dsimp [witnessPaths]; simp

private theorem witness_psiV_eq :
    witnessT⁻¹ * angleRotMat witnessArray witnessGrid witnessPaths * witnessT =
      Matrix.of ![![(1 : ℂ), 1], ![0, 0]] := by
  have hTinv : witnessT⁻¹ = witnessTInv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessT, witnessTInv, Matrix.mul_apply]
  rw [hTinv, witness_angleRotMat_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessT, witnessTInv, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]

/-- **Joint non-vacuous domain witness**: constructs a concrete non-degenerate UCyA system
(`N_V = 4, N_H = 8, r = 1, h = 1/2`, `M = 3, f₀ = 1, Δ_F = 1/10, c = 1`,
`N_p = 2, P = 1, N_B = 2`) on which antenna geometry, steering normalization, Step 1 DFT
orthogonality, Algorithm 1 power threshold and minimal cardinality, Step 2 Kronecker
decomposition, MDSI virtual frequency invariance, delay and angle ESPRIT shift-invariance and
parameter recovery, Sylvester minimum-norm matching, and 3D two-path ray intersection
uniqueness and zero projection loss all hold simultaneously. -/
theorem ucya_joint_witness :
    ∃ (A : CylindricalArray) (G : OfdmGrid) (η : Fin 2 → Fin A.numVertLayers)
      (paths : Fin 2 → PropagationPath)
      (r_sig : Fin A.numVertLayers × Fin A.numHorizAntennas → ℂ)
      (T Ψ_D P_D : Matrix (Fin 2) (Fin 2) ℂ) (p₁ p₂ q : EuclideanSpace ℝ (Fin 3)),
      A.numVertLayers = 4 ∧ A.numHorizAntennas = 8 ∧ A.radius = 1 ∧ A.vertSpacing = 1 / 2 ∧
      G.numSubcarriers = 3 ∧ G.baseFreq = 1 ∧ G.spacing = 1 / 10 ∧ G.lightSpeed = 1 ∧
      totalAntennas A = 32 ∧ 0 < totalAntennas A ∧ paths 0 ≠ paths 1 ∧ Function.Injective η ∧
      (∀ l : Fin 2, ∀ m : Fin 3,
        ∑ p : Fin A.numVertLayers × Fin A.numHorizAntennas,
          ‖ucyaSteering A.numVertLayers A.numHorizAntennas (subcarrierFreq G m)
            A.radius A.vertSpacing G.lightSpeed
            (paths l).azimuth (paths l).elevation p‖ ^ 2 = 1) ∧
      ((vertDftMat A.numVertLayers)ᴴ * vertDftMat A.numVertLayers = (A.numVertLayers : ℂ) • 1) ∧
      (∀ i : Fin A.numVertLayers, 0 < step1BeamPower A.numVertLayers A.numHorizAntennas r_sig i) ∧
      (let σ := step1BeamPower A.numVertLayers A.numHorizAntennas r_sig;
        (4 / 5 : ℝ) * ∑ i, σ i ≤ ∑ i ∈ greedyBeamSelect σ (4 / 5), σ i ∧
        (greedyBeamSelect σ (4 / 5)).card = 2) ∧
      (∀ m : Fin 3,
        (hybridBeamformerStep2 A.numHorizAntennas 1 η)ᴴ *ᵥ channelVector A G paths m =
          fun pq ↦ ∑ l : Fin 2, (paths l).gain *
            Complex.exp (-Complex.I * ↑(2 * Real.pi * subcarrierFreq G m * (paths l).delay)) *
            (vertTransformedSteering A.numVertLayers η (subcarrierFreq G m) A.vertSpacing
              G.lightSpeed (paths l).elevation pq.1 *
             horizTransformedSteering A.numHorizAntennas 1 (subcarrierFreq G m) A.radius
              G.lightSpeed (paths l).azimuth (paths l).elevation pq.2)) ∧
      (∀ m : Fin 3, ∀ φ θ : ℝ,
        vertTransformedSteering A.numVertLayers η (subcarrierFreq G m)
          (virtualVertSpacing G.baseFreq (subcarrierFreq G m) A.vertSpacing) G.lightSpeed θ =
          vertTransformedSteering A.numVertLayers η G.baseFreq A.vertSpacing G.lightSpeed θ ∧
        horizTransformedSteering A.numHorizAntennas 1 (subcarrierFreq G m)
          (virtualRadius G.baseFreq (subcarrierFreq G m) A.radius) G.lightSpeed φ θ =
          horizTransformedSteering A.numHorizAntennas 1 G.baseFreq A.radius G.lightSpeed φ θ) ∧
      (∀ l : Fin 2, (1 : ℝ) + |2 * Real.pi * G.baseFreq * A.radius *
        Real.sin (paths l).elevation / G.lightSpeed| < (A.numHorizAntennas : ℝ)) ∧
      IsUnit T ∧ T ≠ 1 ∧
      (let U := spaceTimeResponseMat A G G.numSubcarriers 1 η paths
       let E_s := U * T
       (∀ m : ℕ, (hm1 : m + 1 < G.numSubcarriers) →
         (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * U).row ⟨m + 1, hm1⟩ =
           ((delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * U) *
             delayRotMat G paths).row ⟨m, Nat.lt_of_succ_lt hm1⟩ ∧
         (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s).row ⟨m + 1, hm1⟩ =
           ((delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s) *
             (T⁻¹ * delayRotMat G paths * T)).row ⟨m, Nat.lt_of_succ_lt hm1⟩) ∧
       (∀ l : Fin 2,
         ((Complex.I * Complex.log (Complex.exp (-Complex.I *
           ↑(2 * Real.pi * G.spacing * (paths l).delay)))) / (2 * Real.pi * G.spacing)).re =
           (paths l).delay) ∧
       pencilF0 A.numVertLayers η * (vertSelMat 2 1 *
           (angleSelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * U)) * angleRotMat A G paths =
         pencilF1 A.numVertLayers η * (vertSelMat 2 1 *
           (angleSelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * U)) ∧
       pencilF0 A.numVertLayers η * (vertSelMat 2 1 *
           (angleSelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s)) *
           (T⁻¹ * angleRotMat A G paths * T) =
         pencilF1 A.numVertLayers η * (vertSelMat 2 1 *
           (angleSelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s)) ∧
       (∀ l : Fin 2,
         Real.arccos (G.lightSpeed * Real.arctan (Real.tan (Real.pi * G.baseFreq *
           A.vertSpacing * Real.cos (paths l).elevation / G.lightSpeed)) /
           (Real.pi * G.baseFreq * A.vertSpacing)) = (paths l).elevation)) ∧
      (let Ψ_V := T⁻¹ * angleRotMat A G paths * T
       Ψ_V * Ψ_D - Ψ_D * Ψ_V ≠ 0 ∧
       Matrix.kroneckerSum Ψ_Vᵀ (-Ψ_V) *ᵥ P_D.vec = (Ψ_V * Ψ_D - Ψ_D * Ψ_V).vec ∧
       (Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D) ∧
       (Ψ_D + sylvesterPerturbation Ψ_D Ψ_V) * Ψ_V =
         Ψ_V * (Ψ_D + sylvesterPerturbation Ψ_D Ψ_V) ∧
       ∑ i : Fin 2, ∑ j : Fin 2, ‖sylvesterPerturbation Ψ_D Ψ_V i j‖ ^ 2 ≤
         ∑ i : Fin 2, ∑ j : Fin 2, ‖P_D i j‖ ^ 2) ∧
      (let d₀ := aoaDirectionVector (paths 0).azimuth (paths 0).elevation
       let d₁ := aoaDirectionVector (paths 1).azimuth (paths 1).elevation
       ‖d₀‖ = 1 ∧ ‖d₁‖ = 1 ∧ d₁ ≠ 0 ∧ (¬ ∃ α : ℝ, d₀ = α • d₁) ∧
       q = knownOffsetPosition p₁ G.lightSpeed (paths 0).delay 0
         (paths 0).azimuth (paths 0).elevation ∧
       q = knownOffsetPosition p₂ G.lightSpeed (paths 1).delay 0
         (paths 1).azimuth (paths 1).elevation ∧
       (∀ s' t' : ℝ, p₁ + s' • d₀ = p₂ + t' • d₁ →
         s' = G.lightSpeed * (paths 0).delay ∧ t' = G.lightSpeed * (paths 1).delay) ∧
       twoPathProjectionLoss p₁ p₂ d₀ d₁ q G.lightSpeed
         ((paths 0).delay - (paths 1).delay) 1
         (G.lightSpeed * (paths 0).delay) (G.lightSpeed * (paths 1).delay) = 0) := by
  let Ψ_D_true : Matrix (Fin 2) (Fin 2) ℂ :=
    witnessT⁻¹ * delayRotMat witnessGrid witnessPaths * witnessT
  let Ψ_D : Matrix (Fin 2) (Fin 2) ℂ := Ψ_D_true - witnessPD
  refine ⟨witnessArray, witnessGrid, witnessEta, witnessPaths, witnessSignal,
    witnessT, Ψ_D, witnessPD, witnessP1, witnessP2, witnessQ, ?_⟩
  have hpi := Real.pi_pos
  have hcos : ∀ l : Fin 2, Real.cos (vertBeamPhaseAngle witnessGrid.baseFreq
      witnessArray.vertSpacing witnessGrid.lightSpeed (witnessPaths l).elevation / 2) ≠ 0 := by
    intro l; fin_cases l <;> dsimp [witnessPaths]
    · rw [vertBeamPhaseAngle_apply, Real.cos_pi_div_three,
        show 2 * Real.pi * 1 * (1 / 2 : ℝ) * (1 / 2) / 1 / 2 = Real.pi / 4 by ring,
        Real.cos_pi_div_four]; positivity
    · simp [vertBeamPhaseAngle_apply]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by norm_num [totalAntennas_apply],
    by norm_num [totalAntennas_apply], ?_, witnessEta_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    witnessT_isUnit, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_arg PropagationPath.delay h; simp [witnessPaths] at this
  · intro l m; exact sum_normSq_ucyaSteering witnessArray.hN_V witnessArray.hN_H _ _ _ _ _ _
  · exact vertDftMat_conjTranspose_mul_self witnessArray.hN_V
  · intro i; rw [witness_step1BeamPower_eq i]; fin_cases i <;> norm_num
  · exact ⟨greedyBeamSelect_threshold _ _ (fun i ↦ step1BeamPower_nonneg _ _ _ i)
      (by norm_num), witness_greedy_card⟩
  · intro m; exact hybridBeamformerStep2_conjTranspose_mulVec_channelVector _ _ _ m 1 _
  · intro m φ θ; have hvf := subcarrierFreq_ne_zero witnessGrid m
    exact ⟨vertTransformedSteering_virtual _ witnessEta hvf _ _ _ _,
      horizTransformedSteering_virtual _ _ hvf _ _ _ _ _⟩
  · intro l; have hN_H : (witnessArray.numHorizAntennas : ℝ) = 8 := by norm_num
    rw [show |2 * Real.pi * 1 * 1 * Real.sin (witnessPaths l).elevation / 1| =
      2 * Real.pi * |Real.sin (witnessPaths l).elevation| by
        rw [mul_one, mul_one, div_one, abs_mul, abs_of_pos (by positivity)]]
    nlinarith [Real.pi_lt_d2, Real.abs_sin_le_one (witnessPaths l).elevation]
  · intro h; have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [witnessT] at h01
  · refine ⟨fun m hm1 ↦ ⟨delaySubmat_row_succ _ _ _ _ _ hm1,
      signalSubspace_delay_shift _ _ _ _ _ witnessT_isUnit rfl hm1⟩, ?_,
      pencilF0_mul_vertSubmat_mul_angleRotMat _ _ _ _ _ hcos,
      signalSubspace_angle_pencil _ _ _ _ _ witnessT_isUnit rfl hcos, ?_⟩
    · intro l; refine delay_recovery_of_eigenvalue witnessGrid (by norm_num) ?_
      fin_cases l <;> simp [witnessPaths] <;> nlinarith
    · intro l; refine elevation_recovery_of_eigenvalue_Ioo ?_ ?_
        witnessGrid.hf₀ witnessArray.hh witnessGrid.hc
      · fin_cases l <;>
          exact ⟨by dsimp [witnessPaths]; positivity, by dsimp [witnessPaths]; linarith⟩
      · rw [abs_of_pos (by positivity)]; linarith
  · let Ψ_V := witnessT⁻¹ * angleRotMat witnessArray witnessGrid witnessPaths * witnessT
    have hcomm_diag : delayRotMat witnessGrid witnessPaths *
        angleRotMat witnessArray witnessGrid witnessPaths =
        angleRotMat witnessArray witnessGrid witnessPaths *
          delayRotMat witnessGrid witnessPaths := by
      simp [delayRotMat_def, angleRotMat_def, Matrix.diagonal_mul_diagonal, mul_comm]
    have hTTinv : witnessT * witnessT⁻¹ = 1 :=
      Matrix.mul_nonsing_inv witnessT ((Matrix.isUnit_iff_isUnit_det witnessT).mp witnessT_isUnit)
    have hcomm_true : Ψ_D_true * Ψ_V = Ψ_V * Ψ_D_true := by
      have hconj : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
          (witnessT⁻¹ * A * witnessT) * (witnessT⁻¹ * B * witnessT) =
            witnessT⁻¹ * (A * B) * witnessT := fun A B ↦ by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc witnessT, hTTinv, Matrix.one_mul]
      exact (hconj _ _).trans
        ((congr_arg (witnessT⁻¹ * · * witnessT) hcomm_diag).trans (hconj _ _).symm)
    have hP0_sol : (Ψ_D + witnessPD) * Ψ_V = Ψ_V * (Ψ_D + witnessPD) := by
      simpa [Ψ_D, sub_add_cancel] using hcomm_true
    have hne_comm : Ψ_V * Ψ_D - Ψ_D * Ψ_V ≠ 0 := by
      intro hzero
      have hPD_comm : witnessPD * Ψ_V = Ψ_V * witnessPD := by
        rw [show witnessPD = Ψ_D_true - Ψ_D by simp [Ψ_D], Matrix.sub_mul, Matrix.mul_sub,
          hcomm_true, (sub_eq_zero.mp hzero).symm]
      have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hPD_comm
      dsimp [Ψ_V] at h01; rw [witness_psiV_eq] at h01
      simp [witnessPD, Matrix.mul_apply, Fin.sum_univ_two] at h01
    obtain ⟨hmin_sol, hmin_norm⟩ :=
      sylvester_matching_min_frob_of_solution Ψ_D Ψ_V witnessPD hP0_sol
    exact ⟨hne_comm, (sylvester_matching_vec_iff_commutes Ψ_D Ψ_V witnessPD).mpr hP0_sol,
      hP0_sol, hmin_sol, hmin_norm⟩
  · have hd₀ : aoaDirectionVector (witnessPaths 0).azimuth (witnessPaths 0).elevation =
        WithLp.toLp 2 ![Real.sqrt 3 / 2, 0, 1 / 2] := by
      ext i; fin_cases i <;> simp [witnessPaths, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have hd₁ : aoaDirectionVector (witnessPaths 1).azimuth (witnessPaths 1).elevation =
        WithLp.toLp 2 ![0, 1, 0] := by ext i; fin_cases i <;> simp [witnessPaths]
    have hd₁_ne : aoaDirectionVector (witnessPaths 1).azimuth (witnessPaths 1).elevation ≠ 0 := by
      intro h; have := congr_fun (congr_arg WithLp.ofLp h) 1; rw [hd₁] at this; norm_num at this
    have hnc : ¬ ∃ α : ℝ,
        aoaDirectionVector (witnessPaths 0).azimuth (witnessPaths 0).elevation =
          α • aoaDirectionVector (witnessPaths 1).azimuth (witnessPaths 1).elevation := by
      rintro ⟨α, hα⟩; have h2 := congr_fun (congr_arg WithLp.ofLp hα) 2
      rw [hd₀, hd₁] at h2; norm_num at h2
    have hq₁ : witnessQ = knownOffsetPosition witnessP1 witnessGrid.lightSpeed
        (witnessPaths 0).delay 0 (witnessPaths 0).azimuth (witnessPaths 0).elevation := by
      rw [knownOffsetPosition_apply, hd₀]; ext i
      fin_cases i <;> simp [witnessQ, witnessP1, witnessPaths]; ring
    have hq₂ : witnessQ = knownOffsetPosition witnessP2 witnessGrid.lightSpeed
        (witnessPaths 1).delay 0 (witnessPaths 1).azimuth (witnessPaths 1).elevation := by
      rw [knownOffsetPosition_apply, hd₁]; ext i
      fin_cases i <;> simp [witnessQ, witnessP2, witnessPaths]
    refine ⟨norm_aoaDirectionVector _ _, norm_aoaDirectionVector _ _, hd₁_ne, hnc, hq₁, hq₂,
      fun s' t' hst ↦ twoPathRay_unique_intersection hd₁_ne hnc
        (by simpa [knownOffsetPosition_apply] using hq₁.symm.trans hq₂) hst, ?_⟩
    rw [twoPathProjectionLoss_eq_zero_iff _ _ _ _ _ _ _ one_pos]
    refine ⟨by simpa [knownOffsetPosition_apply] using hq₁,
      by simpa [knownOffsetPosition_apply] using hq₂, by simp [witnessPaths]⟩

end Papers.arxiv_2102_10746
