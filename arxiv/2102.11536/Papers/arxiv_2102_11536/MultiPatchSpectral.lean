module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2102_11536.Defs
public import Papers.arxiv_2102_11536.MultiPatchPreconditioner
public import Papers.arxiv_2102_11536.SinglePatchPreconditioner

import all Papers.arxiv_2102_11536.MultiPatchPreconditioner
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global Basis Linear Independence, Symmetric Conditioning, and 3D Kronecker Factorization

1. Global basis linear independence (`linearIndependent_globalBasis`, `globalModuleBasis`,
   `span_globalBasis_eq_top`, `finrank_globalSpace_eq`).
2. Symmetric preconditioned mass conditioning (`multiPatchPrecondSymmMass`,
   `posDef_multiPatchPrecondInv`, `posDef_multiPatchPrecondSymmMass`,
   `charpoly_multiPatchPrecondSymmMass_eq`, `spectralCond_multiPatchPrecondSymmMass_eq`,
   `spectralCond_multiPatchPrecondSymmMass_le`).
3. 3D Kronecker factorization (`parametricMassKronecker3D`, `posDef_parametricMassKronecker3D`,
   `parametricMass_tensorBasis_eq_kronecker3D`, `tensorIndexEquiv3D`,
   `parametricMass_singlePatchParamBasis3D_eq_kronecker3D`).
4. Joint non-vacuity witness (`exists_conformingMultiPatch_spectral_witness`).
-/

public section
namespace Papers.arxiv_2102_11536
open scoped Matrix Kronecker MatrixOrder
open MeasureTheory

/-! ### 1. Global Basis Linear Independence and Dimension of $V_h$ -/

namespace ConformingMultiPatchSpace
section GlobalBasisIndependence

variable {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
  (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof)

/-- The glued global basis functions span `S.globalSpace`. -/
theorem span_globalBasis_eq_top :
    Submodule.span ℝ (Set.range (fun l : Fin globalNumDof ↦
      (⟨S.globalBasis l, Submodule.subset_span (Set.mem_range_self l)⟩ : S.globalSpace))) = ⊤ := by
  rw [Submodule.eq_top_iff']; rintro ⟨f, hf⟩
  have hf' : f ∈ Submodule.span ℝ (Set.range S.globalBasis) := by rwa [← S.globalSpace_def]
  induction hf' using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨l, rfl⟩; exact Submodule.subset_span ⟨l, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    exact Submodule.add_mem _ (ihx (S.globalSpace_def ▸ hx)) (ihy (S.globalSpace_def ▸ hy))
  | smul a x hx ihx => exact Submodule.smul_mem _ a (ihx (S.globalSpace_def ▸ hx))

private lemma globalBasis_eq_zero_on_patchInterior
    (patchInterior : Fin numPatches → Set (Fin d → ℝ))
    (hdisj : ∀ r s, r ≠ s → Disjoint (patchInterior r) (S.patchClosure s))
    {r : Fin numPatches} {x : Fin d → ℝ} (hx : x ∈ patchInterior r)
    {m : Fin globalNumDof} (hm : ∀ j : Fin (localNumDof r), S.gluingData.gluing r j ≠ m) :
    S.globalBasis m x = 0 := by
  classical
  rw [ConformingMultiPatchSpace.globalBasis_def]; split_ifs with h
  · rcases h with ⟨⟨s, j⟩, hxs, hgl⟩
    exact False.elim (Set.disjoint_left.mp (hdisj r s (by rintro rfl; exact hm j hgl)) hx hxs)
  · rfl

private lemma sum_smul_globalBasis_eq_on_patchInterior
    (patchInterior : Fin numPatches → Set (Fin d → ℝ))
    (hsub : ∀ r, patchInterior r ⊆ S.patchClosure r)
    (hdisj : ∀ r s, r ≠ s → Disjoint (patchInterior r) (S.patchClosure s))
    (c : Fin globalNumDof → ℝ) {r : Fin numPatches} {x : Fin d → ℝ} (hx : x ∈ patchInterior r) :
    (∑ m : Fin globalNumDof, c m • S.globalBasis m) x =
      ∑ j : Fin (localNumDof r), c (S.gluingData.gluing r j) * S.localBasis r j x := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (S.gluingData.gluing r)))]
  · rw [Finset.sum_image (fun i _ j _ hij ↦ S.gluingData.gluing_injective r hij)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [S.globalBasis_eq_localBasis r j (hsub r hx)]
  · intro m _ hm; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hm
    rw [globalBasis_eq_zero_on_patchInterior S patchInterior hdisj hx hm, mul_zero]

variable (patchInterior : Fin numPatches → Set (Fin d → ℝ))
  (hsub : ∀ r, patchInterior r ⊆ S.patchClosure r)
  (hdisj : ∀ r s, r ≠ s → Disjoint (patchInterior r) (S.patchClosure s))
  (hli : ∀ r, LinearIndependent ℝ (fun i (x : patchInterior r) ↦ S.localBasis r i x.1))
include patchInterior hsub hdisj hli

/-- **Global basis linear independence** (`Explicitrev4.tex`, line 832). -/
theorem linearIndependent_globalBasis : LinearIndependent ℝ S.globalBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hsum l
  obtain ⟨r, i, rfl⟩ := S.gluingData.gluing_surjective l
  refine (Fintype.linearIndependent_iff.mp (hli r)) (fun j ↦ c (S.gluingData.gluing r j)) ?_ i
  ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hx0 := congrFun hsum x
  rwa [Pi.zero_apply, sum_smul_globalBasis_eq_on_patchInterior S patchInterior hsub hdisj c hx]
    at hx0

/-- Explicit `Module.Basis (Fin globalNumDof) ℝ S.globalSpace` (`Explicitrev4.tex`, line 832). -/
noncomputable def globalModuleBasis : Module.Basis (Fin globalNumDof) ℝ S.globalSpace :=
  (Module.Basis.span (S.linearIndependent_globalBasis patchInterior hsub hdisj hli)).map
    (LinearEquiv.ofEq _ _ S.globalSpace_def.symm)

/-- Evaluation of `ConformingMultiPatchSpace.globalModuleBasis`. -/
@[simp] theorem globalModuleBasis_apply (l : Fin globalNumDof) :
    (S.globalModuleBasis patchInterior hsub hdisj hli l : (Fin d → ℝ) → ℝ) = S.globalBasis l := by
  rw [globalModuleBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- **Dimension of the conforming multi-patch space**: $\dim(V_h) = N_{\mathrm{dof}}$. -/
theorem finrank_globalSpace_eq : Module.finrank ℝ S.globalSpace = globalNumDof := by
  rw [Module.finrank_eq_card_basis (S.globalModuleBasis patchInterior hsub hdisj hli),
    Fintype.card_fin]

end GlobalBasisIndependence
end ConformingMultiPatchSpace

/-! ### 2. Exact $\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}$ Spectral Conditioning -/

section MultiPatchSymmConditioning
variable {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
  (G : MultiPatchGluing numPatches localNumDof globalNumDof)

private lemma multiPatchPrecondInv_eq_additiveSchwarzPrecondInv
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ) :
    multiPatchPrecondInv G M_cal =
      Matrix.additiveSchwarzPrecondInv (patchRestrictionMatrix G) M_cal := by
  classical
  ext i j
  have h1 := congrFun (multiPatchPrecondInv_mulVec_apply G M_cal (Pi.single j 1)) i
  have h2 : (Matrix.additiveSchwarzPrecondInv (patchRestrictionMatrix G) M_cal *ᵥ
      Pi.single j (1 : ℝ)) i = (∑ r : Fin numPatches, (patchRestrictionMatrix G r)ᵀ *ᵥ
        ((M_cal r)⁻¹ *ᵥ (patchRestrictionMatrix G r *ᵥ Pi.single j (1 : ℝ)))) i := by
    simp only [Matrix.additiveSchwarzPrecondInv_def, Matrix.sum_mulVec,
      Matrix.mul_assoc, Matrix.mulVec_mulVec]
  simpa [Matrix.mulVec_single, mul_one] using h1.trans h2.symm

private lemma multiPatchSchwarzSymmMatrix_eq_additiveSchwarzSymmMatrix
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ) :
    multiPatchSchwarzSymmMatrix G M_cal M =
      Matrix.additiveSchwarzSymmMatrix (patchRestrictionMatrix G) M_cal M := rfl

/-- Symmetrically preconditioned multi-patch mass matrix
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}$ (`Explicitrev4.tex`, line 937). -/
@[expose] noncomputable def multiPatchPrecondSymmMass
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ) :
    Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ :=
  CFC.sqrt (multiPatchPrecondInv G M_cal) * M * CFC.sqrt (multiPatchPrecondInv G M_cal)

/-- Definitional unfolding of `multiPatchPrecondSymmMass`. -/
theorem multiPatchPrecondSymmMass_def
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ) :
    multiPatchPrecondSymmMass G M_cal M =
      CFC.sqrt (multiPatchPrecondInv G M_cal) * M * CFC.sqrt (multiPatchPrecondInv G M_cal) := rfl

/-- Positive definiteness of $\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1}$. -/
theorem posDef_multiPatchPrecondInv
    {M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ}
    (hM_cal : ∀ r, (M_cal r).PosDef) : (multiPatchPrecondInv G M_cal).PosDef := by
  classical
  rw [multiPatchPrecondInv_eq_additiveSchwarzPrecondInv]
  let R := patchRestrictionMatrix G
  let lam : Fin numPatches → ℝ := fun r ↦ if _ : Nonempty (Fin (localNumDof r))
    then ((hM_cal r).inv).isHermitian.isSymm.minEigenvalue else 1
  let c_min : ℝ :=
    if _ : Nonempty (Fin numPatches) then Finset.univ.inf' Finset.univ_nonempty lam else 1
  have hc_min_pos : 0 < c_min := by
    dsimp only [c_min]; split_ifs
    · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
      rw [hr₀]; dsimp only [lam]; split_ifs
      exacts [((hM_cal r₀).inv).isSymm_minEigenvalue_pos, zero_lt_one]
    · exact zero_lt_one
  refine Matrix.posDef_additiveSchwarzPrecondInv (B := 1) Matrix.PosDef.one
    (fun r ↦ (hM_cal r).isHermitian.isSymm) hc_min_pos fun x ↦ ?_
  have hquad_eq : dotProduct x ((1 * Matrix.additiveSchwarzMatrix R M_cal 1) *ᵥ x) =
      ∑ r : Fin numPatches, dotProduct (R r *ᵥ x) ((M_cal r)⁻¹ *ᵥ (R r *ᵥ x)) := by
    rw [Matrix.one_mul, Matrix.additiveSchwarzMatrix_def, Matrix.mul_one,
      Matrix.additiveSchwarzPrecondInv_def, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hpatch_le : ∀ r : Fin numPatches, c_min * dotProduct (R r *ᵥ x) (R r *ᵥ x) ≤
      dotProduct (R r *ᵥ x) ((M_cal r)⁻¹ *ᵥ (R r *ᵥ x)) := by
    intro r; set y := R r *ᵥ x
    by_cases hr : Nonempty (Fin (localNumDof r))
    · refine (mul_le_mul_of_nonneg_right (by
        have hnp : Nonempty (Fin numPatches) := ⟨r⟩
        simp only [c_min, hnp, ↓reduceDIte]; exact Finset.inf'_le lam (Finset.mem_univ r))
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i))).trans ?_
      simp only [lam, hr, ↓reduceDIte]
      exact ((hM_cal r).inv).isHermitian.isSymm.minEigenvalue_mul_dotProduct_le y
    · have _ : IsEmpty (Fin (localNumDof r)) := not_nonempty_iff.mp hr; simp [dotProduct]
  let f : Fin globalNumDof → Σ r, Fin (localNumDof r) := fun l ↦
    ⟨(G.gluing_surjective l).choose, (G.gluing_surjective l).choose_spec.choose⟩
  have hf_gl : ∀ l, G.gluing (f l).1 (f l).2 = l :=
    fun l ↦ (G.gluing_surjective l).choose_spec.choose_spec
  have hinj : Function.Injective f := fun l₁ l₂ h ↦ by rw [← hf_gl l₁, ← hf_gl l₂, h]
  have hnorm_le : dotProduct x x ≤ ∑ r : Fin numPatches, dotProduct (R r *ᵥ x) (R r *ᵥ x) := by
    calc dotProduct x x = ∑ l : Fin globalNumDof, x (G.gluing (f l).1 (f l).2) ^ 2 := by
          simp only [dotProduct, sq]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hf_gl l]
      _ = ∑ p ∈ Finset.univ.image f, x (G.gluing p.1 p.2) ^ 2 := (Finset.sum_image (f :=
          fun p : Σ r, Fin (localNumDof r) ↦ x (G.gluing p.1 p.2) ^ 2)
          (g := f) (s := Finset.univ) fun l₁ _ l₂ _ h ↦ hinj h).symm
      _ ≤ ∑ p : Σ r, Fin (localNumDof r), x (G.gluing p.1 p.2) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ∑ r : Fin numPatches, dotProduct (R r *ᵥ x) (R r *ᵥ x) := by
          rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [dotProduct, R, patchRestrictionMatrix_mulVec_apply, sq]
  rw [hquad_eq, Matrix.one_mulVec]
  calc c_min * dotProduct x x ≤ c_min * ∑ r : Fin numPatches,
        dotProduct (R r *ᵥ x) (R r *ᵥ x) := mul_le_mul_of_nonneg_left hnorm_le hc_min_pos.le
    _ = ∑ r : Fin numPatches, c_min * dotProduct (R r *ᵥ x) (R r *ᵥ x) := Finset.mul_sum _ _ _
    _ ≤ ∑ r : Fin numPatches, dotProduct (R r *ᵥ x) ((M_cal r)⁻¹ *ᵥ (R r *ᵥ x)) :=
        Finset.sum_le_sum fun r _ ↦ hpatch_le r

/-- Positive definiteness of
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}$. -/
theorem posDef_multiPatchPrecondSymmMass
    {M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ}
    (hM_cal : ∀ r, (M_cal r).PosDef)
    {M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ} (hM : M.PosDef) :
    (multiPatchPrecondSymmMass G M_cal M).PosDef := by
  have hS_unit : IsUnit (CFC.sqrt (multiPatchPrecondInv G M_cal)) :=
    (posDef_multiPatchPrecondInv G hM_cal).isStrictlyPositive.isUnit_cfcSqrt _
  rw [multiPatchPrecondSymmMass_def]
  nth_rw 1 [← (CFC.sqrt_nonneg (multiPatchPrecondInv G M_cal)).star_eq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hS_unit).mpr hM

/-- Characteristic polynomial equality
$\chi(\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}) =
\chi(\mathbf{M}^{1/2} \boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}^{1/2})$. -/
theorem charpoly_multiPatchPrecondSymmMass_eq
    {M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ}
    (hM_cal : ∀ r, (M_cal r).PosDef)
    {M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ} (hM : M.PosSemidef) :
    (multiPatchPrecondSymmMass G M_cal M).charpoly =
      (multiPatchSchwarzSymmMatrix G M_cal M).charpoly := by
  have hP_psd : (multiPatchPrecondInv G M_cal).PosSemidef := by
    rw [multiPatchPrecondInv_eq_additiveSchwarzPrecondInv]
    exact Matrix.posSemidef_additiveSchwarzPrecondInv (patchRestrictionMatrix G) hM_cal
  set P_inv := multiPatchPrecondInv G M_cal
  have h1 : CFC.sqrt P_inv * M * CFC.sqrt P_inv =
      (CFC.sqrt P_inv * CFC.sqrt M) * (CFC.sqrt M * CFC.sqrt P_inv) := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self M hM.nonneg]
    simp only [Matrix.mul_assoc]
  have h2 : (CFC.sqrt M * CFC.sqrt P_inv) * (CFC.sqrt P_inv * CFC.sqrt M) =
      multiPatchSchwarzSymmMatrix G M_cal M := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt P_inv),
      CFC.sqrt_mul_sqrt_self P_inv hP_psd.nonneg, ← Matrix.mul_assoc]
    dsimp only [P_inv]; rw [multiPatchPrecondInv_eq_additiveSchwarzPrecondInv,
      ← Matrix.additiveSchwarzSymmMatrix_def,
      ← multiPatchSchwarzSymmMatrix_eq_additiveSchwarzSymmMatrix]
  rw [multiPatchPrecondSymmMass_def, h1, Matrix.charpoly_mul_comm, h2]

private lemma posDef_spectralCond_congr {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A = B) : hA.spectralCond = hB.spectralCond := by
  subst h; rfl

private lemma isUnit_and_posSemidef_of_posDef_sandwich {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (h : (CFC.sqrt A * B * CFC.sqrt A).PosDef) :
    IsUnit (CFC.sqrt A) ∧ A.PosSemidef := by
  have hdet : IsUnit (CFC.sqrt A * B * CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hA_det := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet)
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hA_det, ?_⟩
  by_contra hnot; have hzero : CFC.sqrt A = 0 := by
    rw [CFC.sqrt_eq_cfc]
    exact cfc_apply_of_not_predicate A fun hle ↦ hnot (Matrix.nonneg_iff_posSemidef.mp hle)
  rw [hzero, Matrix.det_zero] at hA_det; exact not_isUnit_zero hA_det

/-- Exact Euclidean spectral condition number equality
$\kappa(\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}) =
\kappa(\mathbf{M}^{1/2} \boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}^{1/2})$. -/
theorem spectralCond_multiPatchPrecondSymmMass_eq
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ)
    (h1 : (multiPatchPrecondSymmMass G M_cal M).PosDef)
    (h2 : (multiPatchSchwarzSymmMatrix G M_cal M).PosDef) :
    h1.spectralCond = h2.spectralCond := by
  by_cases hne : Nonempty (Fin globalNumDof)
  · set P_inv := multiPatchPrecondInv G M_cal
    have h2' : (CFC.sqrt M * P_inv * CFC.sqrt M).PosDef := by
      rwa [multiPatchSchwarzSymmMatrix_eq_additiveSchwarzSymmMatrix,
        Matrix.additiveSchwarzSymmMatrix_def, ← multiPatchPrecondInv_eq_additiveSchwarzPrecondInv]
        at h2
    obtain ⟨hM_sqrt_unit, hM_psd⟩ := isUnit_and_posSemidef_of_posDef_sandwich h2'
    obtain ⟨hP_sqrt_unit, hP_psd⟩ := isUnit_and_posSemidef_of_posDef_sandwich h1
    let L : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ := CFC.sqrt P_inv * CFC.sqrt M
    have hL : IsUnit L := hP_sqrt_unit.mul hM_sqrt_unit
    have htr : ∀ X : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ,
        (CFC.sqrt X)ᵀ = CFC.sqrt X := fun X ↦ by simpa only
      [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
    have hLLT : L * Lᵀ = multiPatchPrecondSymmMass G M_cal M := by
      dsimp only [L]; rw [Matrix.transpose_mul, htr M, htr P_inv, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt M), CFC.sqrt_mul_sqrt_self M hM_psd.nonneg,
        ← Matrix.mul_assoc]; rfl
    have hLTL : Lᵀ * L = multiPatchSchwarzSymmMatrix G M_cal M := by
      dsimp only [L]; rw [Matrix.transpose_mul, htr M, htr P_inv, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt P_inv), CFC.sqrt_mul_sqrt_self P_inv hP_psd.nonneg,
        ← Matrix.mul_assoc]
      dsimp only [P_inv]; rw [multiPatchPrecondInv_eq_additiveSchwarzPrecondInv,
        ← Matrix.additiveSchwarzSymmMatrix_def,
        ← multiPatchSchwarzSymmMatrix_eq_additiveSchwarzSymmMatrix]
    calc h1.spectralCond = (Matrix.posDef_self_mul_transpose_of_isUnit hL).spectralCond :=
          posDef_spectralCond_congr h1 _ hLLT.symm
      _ = (Matrix.posDef_transpose_mul_self_of_isUnit hL).spectralCond :=
          Matrix.PosDef.spectralCond_mul_transpose_self_eq hL
      _ = h2.spectralCond := posDef_spectralCond_congr _ h2 hLTL
  · have _ : IsEmpty (Fin globalNumDof) := not_nonempty_iff.mp hne
    simp only [Matrix.PosDef.spectralCond_def, Matrix.IsSymm.minEigenvalue_def,
      Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty]

/-- **Exact $\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}$ conditioning bound** (`Explicitrev4.tex`, line 937):
$\kappa(\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2} \mathbf{M}
\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1/2}) \le C N_{\mathrm{adj}}^2$ with
$C = (\gamma_2 / \gamma_1)^2 (c_2 / c_1) \rho_{\mathrm{diag}}$. -/
theorem spectralCond_multiPatchPrecondSymmMass_le [NeZero globalNumDof]
    {M_loc M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ}
    {c₁ c₂ γ₁ γ₂ ρ_diag : ℝ} (hc₁ : 0 < c₁) (hγ₁ : 0 < γ₁) (hρ : 0 < ρ_diag)
    (hM_loc : ∀ r, (M_loc r).PosDef) (hM_cal : ∀ r, (M_cal r).PosDef)
    (hprec_equiv : ∀ r (w : Fin (localNumDof r) → ℝ),
      c₁ * dotProduct w (M_cal r *ᵥ w) ≤ dotProduct w (M_loc r *ᵥ w) ∧
      dotProduct w (M_loc r *ᵥ w) ≤ c₂ * dotProduct w (M_cal r *ᵥ w))
    (hriesz_loc : ∀ r (w : Fin (localNumDof r) → ℝ),
      γ₁ * ∑ i, w i ^ 2 * M_loc r i i ≤ dotProduct w (M_loc r *ᵥ w) ∧
      dotProduct w (M_loc r *ᵥ w) ≤ γ₂ * ∑ i, w i ^ 2 * M_loc r i i)
    (hiface_diag : ∀ r s (i : Fin (localNumDof r)) (j : Fin (localNumDof s)),
      G.gluing r i = G.gluing s j → M_loc s j j ≤ ρ_diag * M_loc r i i) :
    let M := multiPatchMassMatrix G M_loc
    ∃ hPrecondSymm : (multiPatchPrecondSymmMass G M_cal M).PosDef,
      hPrecondSymm.spectralCond ≤
        ((γ₂ / γ₁) ^ 2 * (c₂ / c₁) * ρ_diag) * (G.maxAdjPatches : ℝ) ^ 2 := by
  intro M
  obtain ⟨hSymm, hcond⟩ := spectralCond_multiPatchSchwarzSymmMatrix_le
    G hc₁ hγ₁ hρ hM_loc hM_cal hprec_equiv hriesz_loc hiface_diag
  have hPrecondSymm : (multiPatchPrecondSymmMass G M_cal M).PosDef :=
    posDef_multiPatchPrecondSymmMass G hM_cal (posDef_multiPatchMassMatrix G hM_loc)
  exact ⟨hPrecondSymm, by
    rwa [spectralCond_multiPatchPrecondSymmMass_eq G M_cal M hPrecondSymm hSymm]⟩

end MultiPatchSymmConditioning

/-! ### 3. 3D Kronecker-Product Parametric Mass Factorization -/

/-- Trivariate Kronecker-product parametric mass matrix
$(\widehat{\mathbf{M}}_1 \otimes_K \widehat{\mathbf{M}}_2) \otimes_K \widehat{\mathbf{M}}_3$
(`Explicitrev4.tex`, Section 5.6). -/
@[expose] noncomputable def parametricMassKronecker3D
    (n₁ n₂ n₃ p₁ p₂ p₃ : ℕ) (ξ₁ ξ₂ ξ₃ : ℕ → ℝ) :
    Matrix ((Fin (n₁ + 1) × Fin (n₂ + 1)) × Fin (n₃ + 1))
      ((Fin (n₁ + 1) × Fin (n₂ + 1)) × Fin (n₃ + 1)) ℝ :=
  (univariateParamMass n₁ p₁ ξ₁ ⊗ₖ univariateParamMass n₂ p₂ ξ₂) ⊗ₖ
    univariateParamMass n₃ p₃ ξ₃

/-- Definitional unfolding of `parametricMassKronecker3D`. -/
theorem parametricMassKronecker3D_def (n₁ n₂ n₃ p₁ p₂ p₃ : ℕ) (ξ₁ ξ₂ ξ₃ : ℕ → ℝ) :
    parametricMassKronecker3D n₁ n₂ n₃ p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ =
      (univariateParamMass n₁ p₁ ξ₁ ⊗ₖ univariateParamMass n₂ p₂ ξ₂) ⊗ₖ
        univariateParamMass n₃ p₃ ξ₃ := rfl

/-- Entry formula for `parametricMassKronecker3D`. -/
@[simp, grind =] theorem parametricMassKronecker3D_apply
    (n₁ n₂ n₃ p₁ p₂ p₃ : ℕ) (ξ₁ ξ₂ ξ₃ : ℕ → ℝ)
    (i j : (Fin (n₁ + 1) × Fin (n₂ + 1)) × Fin (n₃ + 1)) :
    parametricMassKronecker3D n₁ n₂ n₃ p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ i j =
      univariateParamMass n₁ p₁ ξ₁ i.1.1 j.1.1 *
        univariateParamMass n₂ p₂ ξ₂ i.1.2 j.1.2 *
        univariateParamMass n₃ p₃ ξ₃ i.2 j.2 := rfl

/-- Positive definiteness of `parametricMassKronecker3D` via `Matrix.PosDef.kronecker`. -/
theorem posDef_parametricMassKronecker3D {n₁ n₂ n₃ p₁ p₂ p₃ : ℕ} {ξ₁ ξ₂ ξ₃ : ℕ → ℝ}
    (h₁ : (univariateParamMass n₁ p₁ ξ₁).PosDef)
    (h₂ : (univariateParamMass n₂ p₂ ξ₂).PosDef)
    (h₃ : (univariateParamMass n₃ p₃ ξ₃).PosDef) :
    (parametricMassKronecker3D n₁ n₂ n₃ p₁ p₂ p₃ ξ₁ ξ₂ ξ₃).PosDef :=
  (h₁.kronecker h₂).kronecker h₃

/-- Kronecker-product factorization of the 3D tensor-product parametric mass matrix
$\widehat{\mathbf{M}} = (\widehat{\mathbf{M}}_1 \otimes_K \widehat{\mathbf{M}}_2) \otimes_K
\widehat{\mathbf{M}}_3$ (`Explicitrev4.tex`, Section 5.6). -/
theorem parametricMass_tensorBasis_eq_kronecker3D (n₁ n₂ n₃ p₁ p₂ p₃ : ℕ) (ξ₁ ξ₂ ξ₃ : ℕ → ℝ) :
    parametricMass (d := 3)
        (fun (i : (Fin (n₁ + 1) × Fin (n₂ + 1)) × Fin (n₃ + 1)) (x : Fin 3 → ℝ) ↦
          BSpline.tensorBasis
            (BSpline.tensorBasis (fun i₁ x₁ ↦ BSpline.clampedBasis ξ₁ p₁ n₁ i₁.1 x₁)
              (fun i₂ x₂ ↦ BSpline.clampedBasis ξ₂ p₂ n₂ i₂.1 x₂))
            (fun i₃ x₃ ↦ BSpline.clampedBasis ξ₃ p₃ n₃ i₃.1 x₃) i ((x 0, x 1), x 2)) =
      parametricMassKronecker3D n₁ n₂ n₃ p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ := by
  ext i j
  rw [parametricMass_apply, parametricMassKronecker3D_apply,
    univariateParamMass_apply, univariateParamMass_apply, univariateParamMass_apply]
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)))).trans MeasurableEquiv.prodAssoc.symm
  have he : MeasurePreserving e volume volume :=
    ((volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm.comp
      ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  have he_apply : ∀ x : Fin 3 → ℝ, e x = ((x 0, x 1), x 2) := fun x ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_apply]; rfl
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hpre : parametricUnitCube 3 = e ⁻¹' ((I ×ˢ I) ×ˢ I) := by
    ext x; simp only [parametricUnitCube_def, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_preimage, Set.mem_prod, he_apply, I]
    exact ⟨fun hx ↦ ⟨⟨hx 0, hx 1⟩, hx 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ k ↦ by fin_cases k <;> assumption⟩
  let f₁ : ℝ → ℝ := fun z ↦
    BSpline.clampedBasis ξ₁ p₁ n₁ i.1.1.1 z * BSpline.clampedBasis ξ₁ p₁ n₁ j.1.1.1 z
  let f₂ : ℝ → ℝ := fun z ↦
    BSpline.clampedBasis ξ₂ p₂ n₂ i.1.2.1 z * BSpline.clampedBasis ξ₂ p₂ n₂ j.1.2.1 z
  let f₃ : ℝ → ℝ := fun z ↦
    BSpline.clampedBasis ξ₃ p₃ n₃ i.2.1 z * BSpline.clampedBasis ξ₃ p₃ n₃ j.2.1 z
  let B3 := BSpline.tensorBasis
    (BSpline.tensorBasis (fun (i₁ : Fin (n₁ + 1)) x₁ ↦ BSpline.clampedBasis ξ₁ p₁ n₁ i₁.1 x₁)
      (fun (i₂ : Fin (n₂ + 1)) x₂ ↦ BSpline.clampedBasis ξ₂ p₂ n₂ i₂.1 x₂))
    (fun (i₃ : Fin (n₃ + 1)) x₃ ↦ BSpline.clampedBasis ξ₃ p₃ n₃ i₃.1 x₃)
  have hfun : (fun x : Fin 3 → ℝ ↦ B3 i ((x 0, x 1), x 2) * B3 j ((x 0, x 1), x 2)) =
      fun x ↦ (f₁ (e x).1.1 * f₂ (e x).1.2) * f₃ (e x).2 := by
    ext x; simp only [he_apply, B3, BSpline.tensorBasis_apply, f₁, f₂, f₃]; ring
  rw [hpre, hfun, he.setIntegral_preimage_emb e.measurableEmbedding
    (fun z : (ℝ × ℝ) × ℝ ↦ (f₁ z.1.1 * f₂ z.1.2) * f₃ z.2) ((I ×ˢ I) ×ˢ I)]
  have hvol : (volume : Measure ((ℝ × ℝ) × ℝ)) = (volume.prod volume).prod volume := by
    simp only [Measure.volume_eq_prod]
  rw [hvol, setIntegral_prod_mul (fun w : ℝ × ℝ ↦ f₁ w.1 * f₂ w.2) f₃ (I ×ˢ I) I,
    setIntegral_prod_mul f₁ f₂ I I]

/-- Reindexing equivalence between `(Fin (n₁ + 1) × Fin (n₂ + 1)) × Fin (n₃ + 1)` and
`∀ k : Fin 3, Fin (![n₁, n₂, n₃] k + 1)` for `singlePatchParamBasis (d := 3)`. -/
def tensorIndexEquiv3D (n₁ n₂ n₃ : ℕ) :
    ((Fin (n₁ + 1) × Fin (n₂ + 1)) × Fin (n₃ + 1)) ≃
      (∀ k : Fin 3, Fin (![n₁, n₂, n₃] k + 1)) where
  toFun i k := match k with | ⟨0, _⟩ => i.1.1 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
  invFun i := ((i 0, i 1), i 2)
  left_inv | ⟨⟨_, _⟩, _⟩ => rfl
  right_inv i := by ext k; fin_cases k <;> rfl

/-- Kronecker-product factorization of the 3D `singlePatchParamBasis` mass matrix. -/
theorem parametricMass_singlePatchParamBasis3D_eq_kronecker3D (n₁ n₂ n₃ p₁ p₂ p₃ : ℕ)
    (ξ₁ ξ₂ ξ₃ : ℕ → ℝ) :
    parametricMass (d := 3)
        (fun i ↦ singlePatchParamBasis (d := 3) ![n₁, n₂, n₃] ![p₁, p₂, p₃] ![ξ₁, ξ₂, ξ₃]
          (tensorIndexEquiv3D n₁ n₂ n₃ i)) =
      parametricMassKronecker3D n₁ n₂ n₃ p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ := by
  rw [← parametricMass_tensorBasis_eq_kronecker3D n₁ n₂ n₃ p₁ p₂ p₃ ξ₁ ξ₂ ξ₃]
  congr 1; ext i x
  have h012 : tensorIndexEquiv3D n₁ n₂ n₃ i 0 = i.1.1 ∧
      tensorIndexEquiv3D n₁ n₂ n₃ i 1 = i.1.2 ∧ tensorIndexEquiv3D n₁ n₂ n₃ i 2 = i.2 :=
    ⟨rfl, rfl, rfl⟩
  simp only [singlePatchParamBasis_apply, Fin.prod_univ_three, BSpline.tensorBasis_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h012.1, h012.2.1, h012.2.2]

/-! ### 4. Joint Multi-Patch Spectral & Basis Non-Vacuity Witness -/

private lemma fin2_eq (t : Fin 2) : t = 0 ∨ t = 1 := by omega
private def witnessGluing : MultiPatchGluing 2 ![2, 2] 3 where
  gluing r i := ⟨r.1 + i.1, by
    have hi : i.1 < 2 := by rcases fin2_eq r with rfl | rfl <;> exact i.2
    omega⟩
  gluing_injective r i j hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp at hv; omega)
  gluing_surjective l := by fin_cases l <;>
    [exact ⟨0, ⟨0, by simp⟩, rfl⟩; exact ⟨0, ⟨1, by simp⟩, rfl⟩; exact ⟨1, ⟨1, by simp⟩, rfl⟩]
private lemma witnessGluing_maxAdjPatches : witnessGluing.maxAdjPatches = 2 := by
  have hmult : ∀ l : Fin 3, witnessGluing.multiplicity l = if l.1 = 1 then 2 else 1 := by decide
  refine le_antisymm (Finset.sup_le fun l _ ↦ ?_) ?_
  · rw [hmult l]; split_ifs <;> decide
  · exact le_of_eq_of_le (by simp [hmult 1]) (witnessGluing.multiplicity_le_maxAdjPatches 1)
private def witnessPatchClosure : Fin 2 → Set (Fin 1 → ℝ) :=
  fun r ↦ Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (r.1 : ℝ) ((r.1 : ℝ) + 1)
private def witnessPatchInterior : Fin 2 → Set (Fin 1 → ℝ) :=
  fun r ↦ Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (r.1 : ℝ) ((r.1 : ℝ) + 1)
private noncomputable def witnessLocalBasis : ∀ r : Fin 2, Fin (![2, 2] r) → (Fin 1 → ℝ) → ℝ :=
  fun r i x ↦ if x 0 ∈ Set.Icc (r.1 : ℝ) ((r.1 : ℝ) + 1) then
    if i.1 = 0 then ((r.1 : ℝ) + 1) - x 0 else x 0 - (r.1 : ℝ) else 0
private lemma witnessPatchClosure_inter_eq_one {r s : Fin 2} (hrs : r ≠ s) {x : Fin 1 → ℝ}
    (hx : x ∈ witnessPatchClosure r ∩ witnessPatchClosure s) : x 0 = 1 := by
  have hx0 := hx.1 0 trivial; have hx1 := hx.2 0 trivial
  rcases fin2_eq r with rfl | rfl <;> rcases fin2_eq s with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add, Nat.cast_one,
      Set.mem_Icc] at hx0 hx1
  exacts [absurd rfl hrs, by linarith [hx0.2, hx1.1], by linarith [hx0.1, hx1.2], absurd rfl hrs]
private noncomputable def witnessMultiPatchSpace : ConformingMultiPatchSpace 1 2 ![2, 2] 3 where
  gluingData := witnessGluing; patchClosure := witnessPatchClosure
  localBasis := witnessLocalBasis
  support_subset r i x hne k _ := by
    fin_cases k; by_contra hmem; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hmem)
  conformity r s i j hgl x hx := by
    by_cases hrs : r = s
    · subst hrs; obtain rfl : i = j := witnessGluing.gluing_injective r hgl; rfl
    · have h1 := witnessPatchClosure_inter_eq_one hrs hx
      rcases fin2_eq r with rfl | rfl <;> rcases fin2_eq s with rfl | rfl <;>
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [witnessGluing, witnessLocalBasis, h1] at hgl ⊢
private lemma witness_local_li_two (r : Fin 2) :
    LinearIndependent ℝ (fun (i : Fin 2) (x : witnessPatchInterior r) ↦
      if x.1 0 ∈ Set.Icc (r.1 : ℝ) ((r.1 : ℝ) + 1) then
        if i.1 = 0 then ((r.1 : ℝ) + 1) - x.1 0 else x.1 0 - (r.1 : ℝ) else 0) := by
  rw [Fintype.linearIndependent_iff]; intro c hsum
  have hp₁ : (fun _ : Fin 1 ↦ (r.1 : ℝ) + 1 / 4) ∈ witnessPatchInterior r :=
    fun k _ ↦ by fin_cases k; simp only [Set.mem_Ioo]; constructor <;> linarith
  have hp₂ : (fun _ : Fin 1 ↦ (r.1 : ℝ) + 3 / 4) ∈ witnessPatchInterior r :=
    fun k _ ↦ by fin_cases k; simp only [Set.mem_Ioo]; constructor <;> linarith
  have e₁ := congrFun hsum ⟨_, hp₁⟩; have e₂ := congrFun hsum ⟨_, hp₂⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at e₁ e₂
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by constructor <;> linarith) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by constructor <;> linarith) h)] at e₁ e₂
  intro i; fin_cases i <;> simp <;> linarith
private lemma witness_linearIndependent_and_finrank :
    LinearIndependent ℝ witnessMultiPatchSpace.globalBasis ∧
      Module.finrank ℝ witnessMultiPatchSpace.globalSpace = 3 := by
  have hsub : ∀ r : Fin 2, witnessPatchInterior r ⊆ witnessMultiPatchSpace.patchClosure r :=
    fun r x hx k hk ↦ Set.Ioo_subset_Icc_self (hx k hk)
  have hdisj : ∀ r s : Fin 2, r ≠ s →
      Disjoint (witnessPatchInterior r) (witnessMultiPatchSpace.patchClosure s) := by
    intro r s hrs; rw [Set.disjoint_left]; intro x hxr hxs
    have h1 := witnessPatchClosure_inter_eq_one hrs ⟨hsub r hxr, hxs⟩
    have hx0 := hxr 0 trivial; rcases fin2_eq r with rfl | rfl <;> simp [h1] at hx0
  have hli : ∀ r : Fin 2, LinearIndependent ℝ
      (fun i (x : witnessPatchInterior r) ↦ witnessMultiPatchSpace.localBasis r i x.1) :=
    fun r ↦ by rcases fin2_eq r with rfl | rfl <;> exact witness_local_li_two _
  exact ⟨witnessMultiPatchSpace.linearIndependent_globalBasis witnessPatchInterior hsub hdisj hli,
    witnessMultiPatchSpace.finrank_globalSpace_eq witnessPatchInterior hsub hdisj hli⟩
private noncomputable def witnessLocalMass (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 3 : ℝ) else 1 / 6
private lemma witnessLocalMass_props : ∀ (n : ℕ) (_ : n = 2), (witnessLocalMass n).PosDef ∧
    ∀ w : Fin n → ℝ, (1 / 2 : ℝ) * ∑ i, w i ^ 2 * witnessLocalMass n i i ≤
      dotProduct w (witnessLocalMass n *ᵥ w) ∧ dotProduct w (witnessLocalMass n *ᵥ w) ≤
      (3 / 2 : ℝ) * ∑ i, w i ^ 2 * witnessLocalMass n i i := by
  rintro _ rfl
  have hquad : ∀ w : Fin 2 → ℝ, dotProduct w (witnessLocalMass 2 *ᵥ w) =
      (1 / 6 : ℝ) * (w 0 ^ 2 + (w 0 + w 1) ^ 2 + w 1 ^ 2) := fun w ↦ by
    simp only [witnessLocalMass, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      zero_ne_one, one_ne_zero, ↓reduceIte]; ring
  refine ⟨?_, fun w ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.IsSymm.ext fun i j ↦ by simp [witnessLocalMass, eq_comm])) fun w hw ↦ ?_
    rw [star_trivial, hquad]
    have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      rcases eq_or_ne (w 0) 0 with h0 | h0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
          fun h1 ↦ hw <| funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> simp [h0, h1])
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    nlinarith [sq_nonneg (w 0 + w 1)]
  · rw [hquad]
    have hdiag : ∑ i : Fin 2, w i ^ 2 * witnessLocalMass 2 i i =
        (1 / 3 : ℝ) * (w 0 ^ 2 + w 1 ^ 2) := by
      simp only [witnessLocalMass, Matrix.of_apply, ↓reduceIte, Fin.sum_univ_two]; ring
    rw [hdiag]; exact ⟨by nlinarith [sq_nonneg (w 0 + w 1)], by nlinarith [sq_nonneg (w 0 - w 1)]⟩

/-- **Joint multi-patch spectral and basis non-vacuity witness** on $[0, 1] \cup [1, 2]$. -/
theorem exists_conformingMultiPatch_spectral_witness :
    ∃ (G : MultiPatchGluing 2 ![2, 2] 3) (S : ConformingMultiPatchSpace 1 2 ![2, 2] 3)
      (patchInterior : Fin 2 → Set (Fin 1 → ℝ))
      (M_loc M_cal : ∀ r : Fin 2, Matrix (Fin (![2, 2] r)) (Fin (![2, 2] r)) ℝ),
      S.gluingData = G ∧ G.maxAdjPatches = 2 ∧
      patchInterior 0 = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) ∧
      patchInterior 1 = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioo (1 : ℝ) 2) ∧
      LinearIndependent ℝ S.globalBasis ∧ Module.finrank ℝ S.globalSpace = 3 ∧
      (∀ l : Fin 3, ContinuousOn (S.globalBasis l) (⋃ r : Fin 2, S.patchClosure r)) ∧
      ∃ hPrecondSymm : (multiPatchPrecondSymmMass G M_cal (multiPatchMassMatrix G M_loc)).PosDef,
        hPrecondSymm.spectralCond ≤
          ((3 / 2) / (1 / 2)) ^ 2 * (1 / 1) * 1 * (G.maxAdjPatches : ℝ) ^ 2 ∧
        ((3 / 2) / (1 / 2)) ^ 2 * (1 / 1) * 1 * (G.maxAdjPatches : ℝ) ^ 2 = 36 := by
  have hcont_S : ∀ l : Fin 3, ContinuousOn (witnessMultiPatchSpace.globalBasis l)
      (⋃ r : Fin 2, witnessMultiPatchSpace.patchClosure r) := by
    refine witnessMultiPatchSpace.continuousOn_globalBasis
      (fun r ↦ isClosed_set_pi fun _ _ ↦ isClosed_Icc) (fun r i ↦ ?_) (fun r s j hno x hx ↦ ?_)
    · refine ContinuousOn.congr ?_ (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hx 0 trivial) h)
      split_ifs
      · exact (continuous_const.sub (continuous_apply 0)).continuousOn
      · exact ((continuous_apply 0).sub continuous_const).continuousOn
    · have hrs : r ≠ s := by rintro rfl; exact hno j rfl
      have h1 := witnessPatchClosure_inter_eq_one hrs hx
      rcases fin2_eq r with rfl | rfl <;> rcases fin2_eq s with rfl | rfl <;>
        rcases fin2_eq j with rfl | rfl <;>
        simp [witnessMultiPatchSpace, witnessGluing, witnessLocalBasis, h1] at hno ⊢
  let M_loc : ∀ r : Fin 2, Matrix (Fin (![2, 2] r)) (Fin (![2, 2] r)) ℝ :=
    fun r ↦ witnessLocalMass (![2, 2] r)
  have hr2 : ∀ r : Fin 2, ![2, 2] r = 2 := fun r ↦ by rcases fin2_eq r with rfl | rfl <;> rfl
  obtain ⟨hPrecondSymm, hcond⟩ := spectralCond_multiPatchPrecondSymmMass_le
    witnessGluing (c₁ := 1) (c₂ := 1) (γ₁ := 1 / 2) (γ₂ := 3 / 2) (ρ_diag := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun r ↦ (witnessLocalMass_props _ (hr2 r)).1) (fun r ↦ (witnessLocalMass_props _ (hr2 r)).1)
    (fun r w ↦ ⟨by linarith, by linarith⟩) (fun r ↦ (witnessLocalMass_props _ (hr2 r)).2)
    (fun r s i j _ ↦ by simp [witnessLocalMass])
  refine ⟨witnessGluing, witnessMultiPatchSpace, witnessPatchInterior, M_loc, M_loc, rfl,
    witnessGluing_maxAdjPatches, ?_, ?_, witness_linearIndependent_and_finrank.1,
    witness_linearIndependent_and_finrank.2, hcont_S, hPrecondSymm, hcond, ?_⟩
  · ext x; simp [witnessPatchInterior]
  · ext x; simp [witnessPatchInterior]; norm_num
  · rw [witnessGluing_maxAdjPatches]; norm_num

end Papers.arxiv_2102_11536
