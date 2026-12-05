module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2101_03451.WellPosedness

/-!
# Propagation of Real-Valuedness and Reductions to Aggregation Models

This module formalizes Sections 2.1–2.2 (`Lemma L2.2` and `\eqref{B-2-1}`–`\eqref{B-4}`) of
`arXiv:2101.03451v1` under standard Lean axioms:

1. **Propagation of real-valuedness (`Lemma L2.2`)**: for any real free-flow matrices `Ω_j` and
   real-valued initial history `φ` on `[-τ, 0]` (`0 < τ`), componentwise complex conjugation
   preserves global solutions of `\eqref{A-1}`; uniqueness (`eqOn_of_isGlobalLHSSol`) forces
   `(z t j α).im = 0` on `[-τ, ∞)` (`im_eq_zero_on_Ici_of_isGlobalLHSSol`,
   `im_eq_zero_of_isGlobalLHSSol`). Combined with conservation of modulus (`Lemma L2.1`) when
   `Ω_j` are skew-symmetric and `‖φ t j‖ = 1`, trajectories remain on the real unit sphere
   `𝕊^{d-1} ⊂ ℝ^d` (`mem_realSphere_of_isGlobalLHSSol`).
2. **Reductions to real Lohe sphere and Kuramoto systems (`\eqref{B-2-1}`, `\eqref{B-3}`,
   `\eqref{B-4}`)**: the `ℝ`-linear isometric embedding `realToHS : RealSphereVec d →ₗᵢ[ℝ] HS d`
   identifies global solutions of the delayed real Lohe sphere system with real-valued global
   solutions of the complete-network delayed LHS system (`isGlobalDelayedLSSol_iff_isGlobalLHSSol`,
   `isGlobalDelayedLSSol_of_real_lhs`), and for `d = 2` the planar polar ansatz reduces the
   delayed Kuramoto model to the delayed real Lohe sphere model
   (`isGlobalDelayedLSSol_of_isGlobalDelayedKuramotoSol`).

## Main declarations

* `mem_skewAdjoint_map_ofReal`
* `im_eq_zero_on_Ici_of_isGlobalLHSSol`, `im_eq_zero_of_isGlobalLHSSol`,
  `mem_realSphere_of_isGlobalLHSSol`
* `realToHS`, `realToHS_def`, `realToHS_apply`, `realToHS_toLp_re_of_im_eq_zero`
* `isGlobalDelayedLSSol_iff_isGlobalLHSSol`, `isGlobalDelayedLSSol_of_real_lhs`,
  `isGlobalDelayedLSSol_of_isGlobalDelayedKuramotoSol`

## Source correspondence

* `arXiv:2101.03451v1`, Section 2.1 (`Lemma L2.2`):
  `mem_skewAdjoint_map_ofReal`, `im_eq_zero_on_Ici_of_isGlobalLHSSol`,
  `im_eq_zero_of_isGlobalLHSSol`.
* `arXiv:2101.03451v1`, Section 2.2 (`\eqref{B-2-1}`, `\eqref{B-3}`, `\eqref{B-4}`):
  `mem_realSphere_of_isGlobalLHSSol`, `realToHS`, `isGlobalDelayedLSSol_iff_isGlobalLHSSol`,
  `isGlobalDelayedLSSol_of_real_lhs`, `isGlobalDelayedLSSol_of_isGlobalDelayedKuramotoSol`.

## Formalization notes

None.
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-! ### 1. Propagation of Real-Valuedness -/

private noncomputable def conjHS {d : ℕ} : HS d →ₗᵢ[ℝ] HS d where
  toFun z := WithLp.toLp 2 (fun α : Fin d ↦ starRingEnd ℂ (z α))
  map_add' z w := by ext α; simp
  map_smul' r z := by ext α; simp
  norm_map' z := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by simp

@[simp]
private lemma conjHS_apply {d : ℕ} (z : HS d) (α : Fin d) :
    conjHS z α = starRingEnd ℂ (z α) := rfl

private lemma inner_conjHS {d : ℕ} (u v : HS d) :
    inner ℂ (conjHS u) (conjHS v) = starRingEnd ℂ (inner ℂ u v) := by
  simp only [PiLp.inner_apply, conjHS_apply, RCLike.inner_apply', starRingEnd_apply,
    star_star, map_sum, map_mul]

private lemma toEuclideanLin_map_ofReal_conjHS {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : HS d) :
    (M.map Complex.ofReal).toEuclideanLin (conjHS u) =
      conjHS ((M.map Complex.ofReal).toEuclideanLin u) := by
  ext α
  change ∑ β : Fin d, ((M α β : ℝ) : ℂ) * starRingEnd ℂ (u β) =
    starRingEnd ℂ (∑ β : Fin d, ((M α β : ℝ) : ℂ) * u β)
  rw [map_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [map_mul, Complex.conj_ofReal]

private lemma conjHS_smul_complex {d : ℕ} (c : ℂ) (u : HS d) :
    conjHS (c • u) = (starRingEnd ℂ c) • conjHS u := by ext α; simp

private lemma lhsRHS_conjHS (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ) (z zτ : Ensemble d N) (j : Fin N) :
    lhsRHS κ₀ κ₁ a (fun k ↦ (Ω_real k).map Complex.ofReal)
        (fun k ↦ conjHS (z k)) (fun k ↦ conjHS (zτ k)) j =
      conjHS (lhsRHS κ₀ κ₁ a (fun k ↦ (Ω_real k).map Complex.ofReal) z zτ j) := by
  simp only [lhsRHS_apply, toEuclideanLin_map_ofReal_conjHS, map_add, conjHS_smul_complex,
    Complex.conj_ofReal, map_sum, inner_conjHS, map_sub]

/-- Componentwise `Complex.ofReal` maps a real skew-symmetric matrix in `skewAdjoint` to a
skew-Hermitian complex matrix in `skewAdjoint`. -/
theorem mem_skewAdjoint_map_ofReal {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    M.map Complex.ofReal ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
  have hM_tr : Mᵀ = -M := by
    simpa [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  ext α β
  have h : M β α = -M α β := congr_fun (congr_fun hM_tr α) β
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
    Complex.conj_ofReal, Matrix.neg_apply, ← Complex.ofReal_neg]
  rw [h]

/-- **Propagation of real-valuedness on `[-τ, ∞)`**: if the free-flow matrices are real and the
initial history `φ` has zero imaginary part on `[-τ, 0]` (`0 < τ`), then any global solution `z`
to the delayed LHS system remains real-valued on `Set.Ici (-τ)`. -/
theorem im_eq_zero_on_Ici_of_isGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ)
    (hφ_im : ∀ t ∈ Set.Icc (-τ) 0, ∀ j α, (φ t j α).im = 0)
    {z : ℝ → Ensemble d N}
    (hz : IsGlobalLHSSol κ₀ κ₁ a (fun j ↦ (Ω_real j).map Complex.ofReal) φ τ z) :
    ∀ t ∈ Set.Ici (-τ), ∀ j α, (z t j α).im = 0 := by
  let zbar : ℝ → Ensemble d N := fun t j ↦ conjHS (z t j)
  have hzbar_sol : IsGlobalLHSSol κ₀ κ₁ a (fun j ↦ (Ω_real j).map Complex.ofReal) φ τ zbar := by
    rw [isGlobalLHSSol_iff] at hz ⊢
    rcases hz with ⟨hinit, hcont, hderiv⟩
    refine ⟨fun t ht ↦ ?_, fun j ↦ conjHS.continuous.comp_continuousOn (hcont j), fun j t ht ↦ ?_⟩
    · ext j α
      have h0 : z t j α = φ t j α := congr_arg (fun v : HS d ↦ v α) (congr_fun (hinit t ht) j)
      simp only [zbar, conjHS_apply, h0]
      exact Complex.conj_eq_iff_im.mpr (hφ_im t ht j α)
    · exact (conjHS.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hderiv j t ht)).congr_deriv
        (lhsRHS_conjHS κ₀ κ₁ a Ω_real (z t) (z (t - τ)) j).symm
  have heq : Set.EqOn zbar z (Set.Ici (-τ)) :=
    eqOn_of_isGlobalLHSSol κ₀ κ₁ a (fun j ↦ (Ω_real j).map Complex.ofReal) φ hτ hzbar_sol hz
  intro t ht j α
  have hconj : starRingEnd ℂ (z t j α) = z t j α := by
    simpa [zbar, conjHS_apply] using
      congr_arg (fun v : HS d ↦ v α) (congr_fun (heq ht) j)
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Propagation of real-valuedness for `t ≥ 0`**: if the free-flow matrices are real and the
initial history `φ` has zero imaginary part on `[-τ, 0]` (`0 < τ`), then any global solution `z`
to the delayed LHS system satisfies `(z t j α).im = 0` for all `t ≥ 0`. -/
theorem im_eq_zero_of_isGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ)
    (hφ_im : ∀ t ∈ Set.Icc (-τ) 0, ∀ j α, (φ t j α).im = 0)
    {z : ℝ → Ensemble d N}
    (hz : IsGlobalLHSSol κ₀ κ₁ a (fun j ↦ (Ω_real j).map Complex.ofReal) φ τ z) :
    ∀ t ≥ 0, ∀ j α, (z t j α).im = 0 :=
  fun t ht ↦ im_eq_zero_on_Ici_of_isGlobalLHSSol κ₀ κ₁ a Ω_real φ hτ hφ_im hz
    t (mem_Ici.mpr (by linarith))

/-- **Positive invariance of the real unit sphere `𝕊^{d-1} ⊂ ℝ^d`**: if `Ω_real j` are real
skew-symmetric matrices and the initial history `φ` on `[-τ, 0]` (`0 < τ`) is real-valued with
unit Euclidean norm, then every global solution `z` to the delayed LHS system remains real-valued
and of unit norm for all `t ≥ 0` and `j : Fin N`. -/
theorem mem_realSphere_of_isGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (hΩ : ∀ j : Fin N, Ω_real j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ)
    (hφ_im : ∀ t ∈ Set.Icc (-τ) 0, ∀ j α, (φ t j α).im = 0)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z : ℝ → Ensemble d N}
    (hz : IsGlobalLHSSol κ₀ κ₁ a (fun j ↦ (Ω_real j).map Complex.ofReal) φ τ z)
    (t : ℝ) (ht : 0 ≤ t) (j : Fin N) :
    (∀ α : Fin d, (z t j α).im = 0) ∧ ‖z t j‖ = 1 :=
  ⟨im_eq_zero_of_isGlobalLHSSol κ₀ κ₁ a Ω_real φ hτ hφ_im hz t ht j,
   norm_eq_one_of_isGlobalLHSSol κ₀ κ₁ a (fun k ↦ (Ω_real k).map Complex.ofReal)
     (fun k ↦ mem_skewAdjoint_map_ofReal (hΩ k)) φ τ hτ.le hφ_norm hz j t ht⟩

/-! ### 2. Reductions to Real Lohe Sphere and Kuramoto Systems -/

/-- Canonical `ℝ`-linear isometric embedding `RealSphereVec d →ₗᵢ[ℝ] HS d` identifying `ℝ^d`
with the real subspace of `ℂ^d`. -/
noncomputable def realToHS {d : ℕ} : RealSphereVec d →ₗᵢ[ℝ] HS d where
  toFun x := WithLp.toLp 2 (fun α : Fin d ↦ ((x α : ℝ) : ℂ))
  map_add' x y := by ext α; simp
  map_smul' r x := by ext α; simp
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by simp

/-- Definitional unfolding for `realToHS` applied to a vector `x`. -/
theorem realToHS_def {d : ℕ} (x : RealSphereVec d) :
    realToHS x = WithLp.toLp 2 (fun α : Fin d ↦ ((x α : ℝ) : ℂ)) := by rfl

/-- Coordinatewise evaluation of `realToHS`. -/
@[simp, grind =]
theorem realToHS_apply {d : ℕ} (x : RealSphereVec d) (α : Fin d) :
    realToHS x α = ((x α : ℝ) : ℂ) := by rfl

/-- Reconstructing a real-valued vector `w : HS d` from its real part via `realToHS`. -/
theorem realToHS_toLp_re_of_im_eq_zero {d : ℕ} {w : HS d} (hw : ∀ α : Fin d, (w α).im = 0) :
    realToHS (WithLp.toLp 2 (fun α ↦ (w α).re)) = w := by
  ext α; simp only [realToHS_apply]; exact Complex.ext rfl (hw α).symm

private noncomputable def hsToRealCLM {d : ℕ} : HS d →L[ℝ] RealSphereVec d :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 (fun α : Fin d ↦ (w α).re)
      map_add' := fun u v ↦ by ext α; simp
      map_smul' := fun r u ↦ by ext α; simp }
    1
    fun w ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ ↦ ?_)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
      have habs := abs_le.mp (Complex.abs_re_le_norm (w α))
      exact sq_le_sq' habs.1 habs.2

@[simp]
private lemma hsToRealCLM_realToHS {d : ℕ} (x : RealSphereVec d) :
    hsToRealCLM (realToHS x) = x := by ext α; rfl

private lemma hasDerivAt_realToHS_iff {d : ℕ} {u : ℝ → RealSphereVec d} {u' : RealSphereVec d}
    {t : ℝ} :
    HasDerivAt (fun s ↦ realToHS (u s)) (realToHS u') t ↔ HasDerivAt u u' t :=
  ⟨fun h ↦ by simpa only [Function.comp_def, hsToRealCLM_realToHS] using
    hsToRealCLM.hasFDerivAt.comp_hasDerivAt t h,
   fun h ↦ realToHS.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h⟩

private lemma continuousOn_realToHS_iff {d : ℕ} {u : ℝ → RealSphereVec d} {s : Set ℝ} :
    ContinuousOn (fun t ↦ realToHS (u t)) s ↔ ContinuousOn u s :=
  ⟨fun h ↦ by simpa only [Function.comp_def, hsToRealCLM_realToHS] using
    hsToRealCLM.continuous.comp_continuousOn h,
   fun h ↦ realToHS.continuous.comp_continuousOn h⟩

private lemma inner_realToHS {d : ℕ} (x y : RealSphereVec d) :
    inner ℂ (realToHS x) (realToHS y) = ((inner ℝ x y : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, realToHS_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma toEuclideanLin_map_ofReal_realToHS {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : RealSphereVec d) :
    (M.map Complex.ofReal).toEuclideanLin (realToHS x) = realToHS (M.toEuclideanLin x) := by
  ext α
  change ∑ β : Fin d, ((M α β : ℝ) : ℂ) * ((x β : ℝ) : ℂ) =
    ((∑ β : Fin d, M α β * x β : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun β _ ↦ (Complex.ofReal_mul _ _).symm

private lemma lhsRHS_realToHS (κ κ₁ : ℝ) {d N : ℕ}
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ) (x xτ : Fin N → RealSphereVec d) (j : Fin N) :
    lhsRHS κ κ₁ (fun _ _ ↦ 1) (fun k ↦ (Ω_real k).map Complex.ofReal)
        (fun k ↦ realToHS (x k)) (fun k ↦ realToHS (xτ k)) j =
      realToHS ((Ω_real j).toEuclideanLin (x j) +
        (κ / (N : ℝ)) • ∑ k ∈ Finset.univ.erase j,
          (‖x j‖ ^ 2 • xτ k - inner ℝ (xτ k) (x j) • x j)) := by
  simp only [lhsRHS_apply, toEuclideanLin_map_ofReal_realToHS, inner_realToHS,
    real_inner_self_eq_norm_sq, real_inner_comm (x j), sub_self, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero, Complex.ofReal_one, one_smul]
  rw [realToHS.map_add, realToHS.map_smul, Complex.coe_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realToHS.map_sub, realToHS.map_smul, realToHS.map_smul, Complex.coe_smul, Complex.coe_smul]

/-- **Equivalence between delayed real Lohe sphere and real-valued delayed LHS solutions**: for any
coupling gains `κ, κ₁ : ℝ`, `x` is a global solution to the delayed real Lohe sphere system if and
only if `realToHS ∘ x` is a global solution to the complete-network delayed LHS system with
free-flow matrices `(Ω_real j).map Complex.ofReal`. -/
theorem isGlobalDelayedLSSol_iff_isGlobalLHSSol (κ κ₁ : ℝ) {d N : ℕ}
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ) (φ_real : ℝ → Fin N → RealSphereVec d)
    (τ : ℝ) (x : ℝ → Fin N → RealSphereVec d) :
    IsGlobalDelayedLSSol κ Ω_real φ_real τ x ↔
      IsGlobalLHSSol κ κ₁ (fun _ _ ↦ 1) (fun j ↦ (Ω_real j).map Complex.ofReal)
        (fun t j ↦ realToHS (φ_real t j)) τ (fun t j ↦ realToHS (x t j)) := by
  rw [isGlobalDelayedLSSol_iff, isGlobalLHSSol_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun t _ ↦ ?_
    exact ⟨fun h ↦ funext fun j ↦ congrArg realToHS (congr_fun h j),
      fun h ↦ funext fun j ↦ realToHS.injective (congr_fun h j)⟩
  · exact forall_congr' fun j ↦ continuousOn_realToHS_iff.symm
  · refine forall₂_congr fun j t ↦ forall_congr' fun _ ↦ ?_
    rw [lhsRHS_realToHS, hasDerivAt_realToHS_iff]

/-- **Extraction of a delayed real Lohe sphere solution from a real-valued delayed LHS solution**:
given a global solution `z` to the complete-network delayed LHS system with real free-flow matrices
`Ω_real j` and real-valued initial history `φ` (`0 < τ`), its componentwise real-part projection is
a global solution to the delayed real Lohe sphere system. -/
theorem isGlobalDelayedLSSol_of_real_lhs (κ κ₁ : ℝ) {d N : ℕ}
    (Ω_real : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (φ : ℝ → Ensemble d N) {τ : ℝ} (hτ : 0 < τ)
    (hφ_im : ∀ t ∈ Set.Icc (-τ) 0, ∀ j α, (φ t j α).im = 0)
    {z : ℝ → Ensemble d N}
    (hz : IsGlobalLHSSol κ κ₁ (fun _ _ ↦ 1)
      (fun j ↦ (Ω_real j).map Complex.ofReal) φ τ z) :
    IsGlobalDelayedLSSol κ Ω_real
      (fun t j ↦ WithLp.toLp 2 (fun α ↦ (φ t j α).re)) τ
      (fun t j ↦ WithLp.toLp 2 (fun α ↦ (z t j α).re)) := by
  have hz_im := im_eq_zero_on_Ici_of_isGlobalLHSSol κ κ₁ (fun _ _ ↦ 1) Ω_real φ hτ hφ_im hz
  let φ_real : ℝ → Fin N → RealSphereVec d :=
    fun t j ↦ WithLp.toLp 2 (fun α ↦ (φ t j α).re)
  let x : ℝ → Fin N → RealSphereVec d :=
    fun t j ↦ WithLp.toLp 2 (fun α ↦ (z t j α).re)
  have hφ_eq : Set.EqOn φ (fun t j ↦ realToHS (φ_real t j)) (Set.Icc (-τ) 0) :=
    fun t ht ↦ funext fun j ↦ (realToHS_toLp_re_of_im_eq_zero (hφ_im t ht j)).symm
  have hz_eq : Set.EqOn z (fun t j ↦ realToHS (x t j)) (Set.Ici (-τ)) :=
    fun t ht ↦ funext fun j ↦ (realToHS_toLp_re_of_im_eq_zero (hz_im t ht j)).symm
  have hz' : IsGlobalLHSSol κ κ₁ (fun _ _ ↦ 1) (fun j ↦ (Ω_real j).map Complex.ofReal)
      (fun t j ↦ realToHS (φ_real t j)) τ (fun t j ↦ realToHS (x t j)) := by
    rw [isGlobalLHSSol_def] at hz ⊢
    exact (hz.congr hτ.le hz_eq).of_eqOn_init hφ_eq
  exact (isGlobalDelayedLSSol_iff_isGlobalLHSSol κ κ₁ Ω_real φ_real τ x).mpr hz'

/-- **Reduction of the delayed Kuramoto model to the delayed real Lohe sphere model on
`𝕊¹ ⊂ ℝ²`**: under the planar polar parameterization `x_j = (cos θ_j, sin θ_j)` with `2 × 2`
infinitesimal rotation matrices `[[0, -ν_j], [ν_j, 0]]`, any global solution `θ` to
`IsGlobalDelayedKuramotoSol κ ν α τ θ` induces a global solution to `IsGlobalDelayedLSSol`. -/
theorem isGlobalDelayedLSSol_of_isGlobalDelayedKuramotoSol (κ : ℝ) {N : ℕ}
    (ν : Fin N → ℝ) (α : ℝ → Fin N → ℝ) (τ : ℝ) (θ : ℝ → Fin N → ℝ)
    (hθ : IsGlobalDelayedKuramotoSol κ ν α τ θ) :
    IsGlobalDelayedLSSol κ
      (fun j ↦ Matrix.of ![![0, -ν j], ![ν j, 0]])
      (fun t j ↦ WithLp.toLp 2 ![Real.cos (α t j), Real.sin (α t j)])
      τ
      (fun t j ↦ WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) := by
  rw [isGlobalDelayedKuramotoSol_iff] at hθ
  rcases hθ with ⟨hinit, hcont, hderiv⟩
  let e₀ : RealSphereVec 2 := WithLp.toLp 2 ![1, 0]
  let e₁ : RealSphereVec 2 := WithLp.toLp 2 ![0, 1]
  have hbasis : ∀ a b : ℝ, WithLp.toLp 2 ![a, b] = a • e₀ + b • e₁ := fun a b ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hfun_eq : ∀ j : Fin N,
      (fun t ↦ WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) =
        fun t ↦ Real.cos (θ t j) • e₀ + Real.sin (θ t j) • e₁ :=
    fun j ↦ funext fun t ↦ hbasis (Real.cos (θ t j)) (Real.sin (θ t j))
  rw [isGlobalDelayedLSSol_iff]
  refine ⟨fun t ht ↦ ?_, fun j ↦ ?_, fun j t ht ↦ ?_⟩
  · ext j i; fin_cases i <;> simp [hinit t ht]
  · rw [hfun_eq j]
    exact ((Real.continuous_cos.comp_continuousOn (hcont j)).smul continuousOn_const).add
      ((Real.continuous_sin.comp_continuousOn (hcont j)).smul continuousOn_const)
  · rw [hfun_eq j]
    set θ' : ℝ :=
      ν j + (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j)
    have hd_lp : HasDerivAt (fun s ↦ Real.cos (θ s j) • e₀ + Real.sin (θ s j) • e₁)
        ((-Real.sin (θ t j) * θ') • e₀ + (Real.cos (θ t j) * θ') • e₁) t :=
      (((hderiv j t ht).cos.smul (hasDerivAt_const t e₀)).add
        ((hderiv j t ht).sin.smul (hasDerivAt_const t e₁))).congr_deriv
        (by simp only [smul_zero, zero_add]; rfl)
    refine hd_lp.congr_deriv ?_
    rw [← hbasis (-Real.sin (θ t j) * θ') (Real.cos (θ t j) * θ')]
    have hnorm_sq : ‖WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]‖ ^ 2 = 1 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]
    have hinner_k : ∀ k : Fin N,
        inner ℝ (WithLp.toLp 2 ![Real.cos (θ (t - τ) k), Real.sin (θ (t - τ) k)])
          (WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) =
          Real.cos (θ (t - τ) k) * Real.cos (θ t j) +
            Real.sin (θ (t - τ) k) * Real.sin (θ t j) := fun k ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    have hΩ_apply : (Matrix.of ![![0, -ν j], ![ν j, 0]] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
        (WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) =
        WithLp.toLp 2 ![-ν j * Real.sin (θ t j), ν j * Real.cos (θ t j)] := by
      ext m
      change (Matrix.of ![![0, -ν j], ![ν j, 0]] *ᵥ ![Real.cos (θ t j), Real.sin (θ t j)]) m = _
      fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsum_comp : ∀ (s : Finset (Fin N)) (f : Fin N → RealSphereVec 2) (i : Fin 2),
        (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := fun s f i ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hpi0 : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b] : RealSphereVec 2) 0 = a := fun _ _ ↦ rfl
    have hpi1 : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b] : RealSphereVec 2) 1 = b := fun _ _ ↦ rfl
    rw [hΩ_apply, hnorm_sq]
    simp_rw [one_smul]
    ext i
    fin_cases i <;> dsimp
    · have hcomp0 : (∑ k ∈ Finset.univ.erase j,
          (WithLp.toLp 2 ![Real.cos (θ (t - τ) k), Real.sin (θ (t - τ) k)] -
            inner ℝ (WithLp.toLp 2 ![Real.cos (θ (t - τ) k), Real.sin (θ (t - τ) k)])
              (WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) •
              WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)])) 0 =
          -Real.sin (θ t j) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j) := by
        rw [hsum_comp _ _ 0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner_k k, hpi0, hpi0]
        linear_combination -Real.cos (θ (t - τ) k) * Real.cos_sq_add_sin_sq (θ t j) +
          Real.sin (θ t j) * Real.sin_sub (θ (t - τ) k) (θ t j)
      rw [hcomp0]; dsimp [θ']; ring
    · have hcomp1 : (∑ k ∈ Finset.univ.erase j,
          (WithLp.toLp 2 ![Real.cos (θ (t - τ) k), Real.sin (θ (t - τ) k)] -
            inner ℝ (WithLp.toLp 2 ![Real.cos (θ (t - τ) k), Real.sin (θ (t - τ) k)])
              (WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) •
              WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)])) 1 =
          Real.cos (θ t j) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j) := by
        rw [hsum_comp _ _ 1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner_k k, hpi1, hpi1]
        linear_combination -Real.sin (θ (t - τ) k) * Real.cos_sq_add_sin_sq (θ t j) -
          Real.cos (θ t j) * Real.sin_sub (θ (t - τ) k) (θ t j)
      rw [hcomp1]; dsimp [θ']; ring

end Papers.arxiv_2101_03451
