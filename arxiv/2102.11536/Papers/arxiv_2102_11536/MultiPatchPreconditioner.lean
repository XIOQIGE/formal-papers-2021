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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2102_11536.Defs
public import Papers.arxiv_2102_11536.SinglePatchPreconditioner

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Patch Additive Schwarz Preconditioner, Application Cost, and Manufactured Solutions

This module formalizes Sections 5.3, 5.5, 5.6, and Section 6 of Behnoudfar et al.
(`Explicitrev4.tex`): conforming multi-patch B-spline gluing properties and patch multiplicity
$N_{\mathrm{adj}}$, global interface continuity of conforming basis functions, the additive
Schwarz mass preconditioner
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} = \sum_{r=1}^{N_{\mathrm{patch}}} (\mathbf{R}^{(r)})^T
(\boldsymbol{\mathcal{M}}^{(r)})^{-1} \mathbf{R}^{(r)}$ with conditioning bound
$\kappa(\mathbf{M}^{1/2} \boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}^{1/2}) \le
C N_{\mathrm{adj}}^2$, $O(N_{\mathrm{dof}})$ application cost via 2D and 3D Kronecker
factorization, and verification of the Section 6 manufactured wave solutions (together with a
counterexample witness for the printed line-976 typo).

## Main declarations

- `MultiPatchGluing.one_le_multiplicity`, `MultiPatchGluing.multiplicity_le_maxAdjPatches`,
  `MultiPatchGluing.one_le_maxAdjPatches`, `MultiPatchGluing.card_patchGlobalIndices`,
  `MultiPatchGluing.sum_localNumDof_eq_sum_multiplicity`,
  `MultiPatchGluing.sum_localNumDof_le_maxAdjPatches_mul`
- `ConformingMultiPatchSpace.continuousOn_globalBasis`
- `patchRestrictionMatrix`, `multiPatchMassMatrix`, `posDef_multiPatchMassMatrix`,
  `multiPatchPrecondInv`, `multiPatchPrecondInv_mulVec_apply`, `multiPatchSchwarzSymmMatrix`,
  `spectralCond_multiPatchSchwarzSymmMatrix_le`
- `singlePatchPrecondInv2D`, `singlePatchPrecond2D_mul_inv`,
  `singlePatchPrecondInv3D`, `singlePatchPrecond3D_mul_inv`,
  `singlePatchApplyFlops`, `singlePatchApplyFlops_le_linear`,
  `multiPatchApplyFlops`, `multiPatchApplyFlops_le_linear`,
  `exists_conformingMultiPatch_cond_witness`
- `manufacturedWave2D`, `manufacturedWave2D_wave_eq`, `printedTypoWave2D`,
  `printedTypoWave2D_not_wave_eq`, `manufacturedDispersion1D`, `manufacturedDispersion1D_wave_eq`,
  `manufacturedWave3D`, `manufacturedWave3D_wave_eq`

## Source correspondence

- `Explicitrev4.tex` (Section 5.3, Eqs. (39)–(44), Assumption 2):
  `MultiPatchGluing` multiplicity bounds, `ConformingMultiPatchSpace.continuousOn_globalBasis`.
- `Explicitrev4.tex` (Section 5.5, Eqs. (50)–(53), Assumption 4):
  `patchRestrictionMatrix`, `multiPatchMassMatrix`,
  `multiPatchPrecondInv`, `multiPatchSchwarzSymmMatrix`,
  `spectralCond_multiPatchSchwarzSymmMatrix_le`.
- `Explicitrev4.tex` (Section 5.6):
  `singlePatchPrecondInv2D`, `singlePatchPrecondInv3D`, `multiPatchPrecondInv_mulVec_apply`,
  `singlePatchApplyFlops`, `multiPatchApplyFlops`.
- `Explicitrev4.tex` (Section 6, lines 954–1114): `manufacturedWave2D_wave_eq`,
  `printedTypoWave2D_not_wave_eq`, `manufacturedDispersion1D_wave_eq`,
  `manufacturedWave3D_wave_eq`.
-/

public section

namespace Papers.arxiv_2102_11536

open scoped Matrix Kronecker

/-! ### 1. Conforming Multi-Patch B-Spline Spaces -/

namespace MultiPatchGluing

variable {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}

/-- Every global degree of freedom has multiplicity $n_l \ge 1$. -/
theorem one_le_multiplicity (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) : 1 ≤ G.multiplicity l := by
  obtain ⟨r, i, hri⟩ := G.gluing_surjective l
  exact Finset.card_pos.mpr ⟨⟨r, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩⟩

/-- Every global degree of freedom satisfies $n_l \le N_{\mathrm{adj}}$. -/
theorem multiplicity_le_maxAdjPatches (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) : G.multiplicity l ≤ G.maxAdjPatches :=
  Finset.le_sup (f := fun l ↦ G.multiplicity l) (Finset.mem_univ l)

/-- When $\dim(V_h) > 0$, $1 \le N_{\mathrm{adj}}$. -/
theorem one_le_maxAdjPatches [NeZero globalNumDof]
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) : 1 ≤ G.maxAdjPatches :=
  (G.one_le_multiplicity 0).trans (G.multiplicity_le_maxAdjPatches 0)

/-- Cardinality $\#\mathcal{J}^{(r)} = N_{\mathrm{dof}}^{(r)}$ (`Explicitrev4.tex`, line 834). -/
theorem card_patchGlobalIndices (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (r : Fin numPatches) : (G.patchGlobalIndices r).card = localNumDof r := by
  rw [patchGlobalIndices_def, Finset.card_image_of_injective _ (G.gluing_injective r),
    Finset.card_univ, Fintype.card_fin]

/-- Double counting of patch-local degrees of freedom:
$\sum_{r} N_{\mathrm{dof}}^{(r)} = \sum_{l \in \mathcal{J}} n_l$. -/
theorem sum_localNumDof_eq_sum_multiplicity
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) :
    ∑ r : Fin numPatches, localNumDof r = ∑ l : Fin globalNumDof, G.multiplicity l := by
  have h1 : ∑ r : Fin numPatches, localNumDof r =
      (Finset.univ : Finset (Σ r : Fin numPatches, Fin (localNumDof r))).card := by
    simp [Fintype.card_sigma]
  rw [h1]
  have h2 := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Σ r : Fin numPatches, Fin (localNumDof r))))
    (t := (Finset.univ : Finset (Fin globalNumDof)))
    (f := fun p : Σ r, Fin (localNumDof r) ↦ G.gluing p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [multiplicity_def, patchPairs_def] using h2

/-- Total local degree-of-freedom count bound
$\sum_{r} N_{\mathrm{dof}}^{(r)} \le N_{\mathrm{adj}} N_{\mathrm{dof}}$. -/
theorem sum_localNumDof_le_maxAdjPatches_mul
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) :
    ∑ r : Fin numPatches, localNumDof r ≤ G.maxAdjPatches * globalNumDof := by
  rw [G.sum_localNumDof_eq_sum_multiplicity]
  calc ∑ l : Fin globalNumDof, G.multiplicity l
      ≤ ∑ _l : Fin globalNumDof, G.maxAdjPatches :=
        Finset.sum_le_sum fun l _ ↦ G.multiplicity_le_maxAdjPatches l
    _ = G.maxAdjPatches * globalNumDof := by simp [Nat.mul_comm]

end MultiPatchGluing

namespace ConformingMultiPatchSpace

/-- Global interface continuity of the conforming multi-patch basis functions $B_l$
across $\overline{\Omega} = \bigcup_{r=1}^{N_{\mathrm{patch}}} \overline{\Omega^{(r)}}$
(`Explicitrev4.tex`, Section 5.3, Assumption 2):
when every patch closure $\overline{\Omega^{(r)}}$ is closed, every local basis function
$B^{(r)}_i$ is continuous on $\overline{\Omega^{(r)}}$, and unglued local basis functions
vanish on patch interfaces $\overline{\Omega^{(r)}} \cap \overline{\Omega^{(s)}}$,
each global basis function $B_l$ is continuous on $\bigcup_r \overline{\Omega^{(r)}}$. -/
theorem continuousOn_globalBasis {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof)
    (hclosed : ∀ r : Fin numPatches, IsClosed (S.patchClosure r))
    (hcont : ∀ (r : Fin numPatches) (i : Fin (localNumDof r)),
      ContinuousOn (S.localBasis r i) (S.patchClosure r))
    (hiface_zero : ∀ r s (j : Fin (localNumDof s)),
      (∀ i : Fin (localNumDof r), S.gluingData.gluing r i ≠ S.gluingData.gluing s j) →
      ∀ x ∈ S.patchClosure r ∩ S.patchClosure s, S.localBasis s j x = 0)
    (l : Fin globalNumDof) :
    ContinuousOn (S.globalBasis l) (⋃ r : Fin numPatches, S.patchClosure r) := by
  have hpatch : ∀ r : Fin numPatches, ContinuousOn (S.globalBasis l) (S.patchClosure r) := by
    intro r
    by_cases hl : ∃ i : Fin (localNumDof r), S.gluingData.gluing r i = l
    · obtain ⟨i, hri⟩ := hl
      exact (hcont r i).congr fun x hx ↦ by
        rw [← hri, S.globalBasis_eq_localBasis r i hx]
    · push Not at hl
      refine continuousOn_const (c := (0 : ℝ)).congr fun x hx ↦ ?_
      classical
      rw [ConformingMultiPatchSpace.globalBasis_def]
      split_ifs with hex
      · obtain ⟨hp1, hp2⟩ := Classical.choose_spec hex
        exact hiface_zero r (Classical.choose hex).1 (Classical.choose hex).2
          (fun i hgl ↦ hl i (hgl.trans hp2)) x ⟨hx, hp1⟩
      · rfl
  have hfin : ∀ t : Finset (Fin numPatches),
      IsClosed (⋃ r ∈ t, S.patchClosure r) ∧
        ContinuousOn (S.globalBasis l) (⋃ r ∈ t, S.patchClosure r) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact ⟨isClosed_empty, continuousOn_empty _⟩
    | @insert a t _ ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact ⟨(hclosed a).union ih.1, (hpatch a).union_of_isClosed ih.2 (hclosed a) ih.1⟩
  simpa using (hfin Finset.univ).2

end ConformingMultiPatchSpace

/-! ### 2. Multi-Patch Additive Schwarz Preconditioner and Conditioning Bound -/

/-- Patch restriction matrix $\mathbf{R}^{(r)} \in \mathbb{R}^{N_{\mathrm{dof}}^{(r)} \times
N_{\mathrm{dof}}}$ mapping global coefficients to patch $r$
(`Explicitrev4.tex`, Eq. (50)). -/
@[expose]
def patchRestrictionMatrix {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) (r : Fin numPatches) :
    Matrix (Fin (localNumDof r)) (Fin globalNumDof) ℝ :=
  Matrix.of fun i l ↦ if G.gluing r i = l then 1 else 0

/-- Entry formula for `patchRestrictionMatrix`. -/
@[simp, grind =]
theorem patchRestrictionMatrix_apply {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (r : Fin numPatches) (i : Fin (localNumDof r)) (l : Fin globalNumDof) :
    patchRestrictionMatrix G r i l = if G.gluing r i = l then 1 else 0 :=
  rfl

/-- Action of $\mathbf{R}^{(r)}$ on a global vector $u$:
$(\mathbf{R}^{(r)} u)_i = u_{G^{(r)}(i)}$. -/
@[simp]
theorem patchRestrictionMatrix_mulVec_apply {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (r : Fin numPatches) (u : Fin globalNumDof → ℝ) (i : Fin (localNumDof r)) :
    (patchRestrictionMatrix G r *ᵥ u) i = u (G.gluing r i) := by
  simp [Matrix.mulVec, dotProduct, patchRestrictionMatrix_apply]

/-- Action of the prolongation $(\mathbf{R}^{(r)})^T$ at a glued index $G^{(r)}(i)$. -/
theorem transpose_patchRestrictionMatrix_mulVec_gluing {numPatches : ℕ}
    {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) (r : Fin numPatches)
    (w : Fin (localNumDof r) → ℝ) (i : Fin (localNumDof r)) :
    ((patchRestrictionMatrix G r)ᵀ *ᵥ w) (G.gluing r i) = w i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, patchRestrictionMatrix_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right_iff.mpr fun h ↦ absurd (G.gluing_injective r h) hji
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Injectivity of the patch prolongation operator $(\mathbf{R}^{(r)})^T$. -/
theorem transpose_patchRestrictionMatrix_mulVec_injective {numPatches : ℕ}
    {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) (r : Fin numPatches) :
    Function.Injective (patchRestrictionMatrix G r)ᵀ.mulVec := by
  intro w₁ w₂ h
  ext i
  have hi := congrFun h (G.gluing r i)
  rwa [transpose_patchRestrictionMatrix_mulVec_gluing,
    transpose_patchRestrictionMatrix_mulVec_gluing] at hi

/-- Assembled multi-patch physical mass matrix
$\mathbf{M} = \sum_{r=1}^{N_{\mathrm{patch}}} (\mathbf{R}^{(r)})^T \mathbf{M}^{(r)}
\mathbf{R}^{(r)}$ (`Explicitrev4.tex`, Section 5.5). -/
def multiPatchMassMatrix {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (M_loc : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ) :
    Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ :=
  ∑ r : Fin numPatches,
    (patchRestrictionMatrix G r)ᵀ * M_loc r * patchRestrictionMatrix G r

/-- Quadratic-form assembly identity
$u^\top \mathbf{M} u = \sum_{r=1}^{N_{\mathrm{patch}}} (\mathbf{R}^{(r)} u)^\top
\mathbf{M}^{(r)} (\mathbf{R}^{(r)} u)$. -/
theorem dotProduct_mulVec_multiPatchMassMatrix {numPatches : ℕ}
    {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (M_loc : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (u : Fin globalNumDof → ℝ) :
    dotProduct u (multiPatchMassMatrix G M_loc *ᵥ u) =
      ∑ r : Fin numPatches,
        dotProduct (patchRestrictionMatrix G r *ᵥ u)
          (M_loc r *ᵥ (patchRestrictionMatrix G r *ᵥ u)) := by
  simp only [multiPatchMassMatrix, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Positive definiteness of the assembled multi-patch mass matrix $\mathbf{M}$ when every patch
mass matrix $\mathbf{M}^{(r)}$ is positive definite. -/
theorem posDef_multiPatchMassMatrix {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    {M_loc : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ}
    (hM_loc : ∀ r, (M_loc r).PosDef) :
    (multiPatchMassMatrix G M_loc).PosDef := by
  have hsym : (multiPatchMassMatrix G M_loc).IsSymm := by
    rw [Matrix.IsSymm, multiPatchMassMatrix, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hM_loc r).isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_mulVec_multiPatchMassMatrix]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hu
  obtain ⟨r₀, i₀, hri₀⟩ := G.gluing_surjective l
  have hRu_ne : patchRestrictionMatrix G r₀ *ᵥ u ≠ 0 := by
    intro h0
    have hi := congrFun h0 i₀
    rw [patchRestrictionMatrix_mulVec_apply, hri₀] at hi
    exact hl hi
  refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · simpa [star_trivial] using
      (hM_loc r).posSemidef.dotProduct_mulVec_nonneg (patchRestrictionMatrix G r *ᵥ u)
  · simpa [star_trivial] using (hM_loc r₀).dotProduct_mulVec_pos hRu_ne

/-- Multi-patch additive Schwarz preconditioner inverse
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} = \sum_{r=1}^{N_{\mathrm{patch}}}
(\mathbf{R}^{(r)})^T (\boldsymbol{\mathcal{M}}^{(r)})^{-1} \mathbf{R}^{(r)}$
(`Explicitrev4.tex`, Eq. (51)). -/
noncomputable def multiPatchPrecondInv {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ) :
    Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ :=
  Matrix.additiveSchwarzPrecondInv (patchRestrictionMatrix G) M_cal

/-- Action of the multi-patch additive Schwarz preconditioner inverse on a global vector $u$:
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} u = \sum_{r=1}^{N_{\mathrm{patch}}}
(\mathbf{R}^{(r)})^T (\boldsymbol{\mathcal{M}}^{(r)})^{-1} (\mathbf{R}^{(r)} u)$
(`Explicitrev4.tex`, Section 5.6, lines 944–953). -/
theorem multiPatchPrecondInv_mulVec_apply {numPatches : ℕ}
    {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (u : Fin globalNumDof → ℝ) :
    multiPatchPrecondInv G M_cal *ᵥ u =
      ∑ r : Fin numPatches,
        (patchRestrictionMatrix G r)ᵀ *ᵥ ((M_cal r)⁻¹ *ᵥ (patchRestrictionMatrix G r *ᵥ u)) := by
  simp only [multiPatchPrecondInv, Matrix.additiveSchwarzPrecondInv_def, Matrix.sum_mulVec,
    Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Symmetrized multi-patch additive Schwarz preconditioned matrix
$\mathbf{M}^{1/2} \boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}^{1/2}$, similar to
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}$ (`Explicitrev4.tex`, line 937). -/
noncomputable def multiPatchSchwarzSymmMatrix {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (M_cal : ∀ r : Fin numPatches, Matrix (Fin (localNumDof r)) (Fin (localNumDof r)) ℝ)
    (M : Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ) :
    Matrix (Fin globalNumDof) (Fin globalNumDof) ℝ :=
  Matrix.additiveSchwarzSymmMatrix (patchRestrictionMatrix G) M_cal M

private lemma partition_of_unity_decomp {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (u : Fin globalNumDof → ℝ) :
    let w : ∀ r : Fin numPatches, Fin (localNumDof r) → ℝ :=
      fun r i ↦ u (G.gluing r i) / (G.multiplicity (G.gluing r i) : ℝ)
    u = ∑ r : Fin numPatches, (patchRestrictionMatrix G r)ᵀ *ᵥ w r := by
  intro w
  ext l
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    patchRestrictionMatrix_apply, ite_mul, one_mul, zero_mul, w]
  have hfiber : ∑ r : Fin numPatches, ∑ i : Fin (localNumDof r),
      (if G.gluing r i = l then u (G.gluing r i) / (G.multiplicity (G.gluing r i) : ℝ) else 0) =
      ∑ p ∈ G.patchPairs l, u l / (G.multiplicity l : ℝ) := by
    have hsig := Fintype.sum_sigma (f := fun p : Σ r : Fin numPatches, Fin (localNumDof r) ↦
      if G.gluing p.1 p.2 = l then u (G.gluing p.1 p.2) / (G.multiplicity (G.gluing p.1 p.2) : ℝ)
      else 0)
    rw [← hsig]
    simp only [MultiPatchGluing.patchPairs_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rw [hp]
    · rfl
  rw [hfiber, Finset.sum_const, nsmul_eq_mul, ← MultiPatchGluing.multiplicity_def]
  have hm_pos : (0 : ℝ) < (G.multiplicity l : ℝ) := Nat.cast_pos.mpr (G.one_le_multiplicity l)
  field_simp [hm_pos.ne']

/-- **Multi-patch additive Schwarz conditioning bound** (`Explicitrev4.tex`, line 937):
$\kappa(\mathbf{M}^{1/2} \boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}^{1/2}) \le
C N_{\mathrm{adj}}^2$ with $C = (\gamma_2 / \gamma_1)^2 (c_2 / c_1) \rho_{\mathrm{diag}}$
independent of $h$ and $N_{\mathrm{patch}}$. -/
theorem spectralCond_multiPatchSchwarzSymmMatrix_le {numPatches : ℕ}
    {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ} [NeZero globalNumDof]
    (G : MultiPatchGluing numPatches localNumDof globalNumDof)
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
    ∃ hSymm : (multiPatchSchwarzSymmMatrix G M_cal M).PosDef,
      hSymm.spectralCond ≤
        ((γ₂ / γ₁) ^ 2 * (c₂ / c₁) * ρ_diag) * (G.maxAdjPatches : ℝ) ^ 2 := by
  intro M
  have hM : M.PosDef := posDef_multiPatchMassMatrix G hM_loc
  have hM_ii_pos : ∀ r i, 0 < M_loc r i i := fun r i ↦ by
    have h := (hM_loc r).dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
      (fun h0 ↦ by have := congrFun h0 i; simp at this)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h
    exact h
  have hγ₂ : 0 < γ₂ := by
    obtain ⟨r₀, i₀, _⟩ := G.gluing_surjective 0
    have hpos := (hM_loc r₀).dotProduct_mulVec_pos (x := Pi.single i₀ (1 : ℝ))
      (fun h0 ↦ by have := congrFun h0 i₀; simp at this)
    have hle := (hriesz_loc r₀ (Pi.single i₀ 1)).2
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, ite_pow, one_pow,
      zero_pow two_ne_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at hpos hle
    exact pos_of_mul_pos_left (lt_of_lt_of_le hpos hle) (hM_ii_pos r₀ i₀).le
  have hc₂ : 0 < c₂ := by
    obtain ⟨r₀, i₀, _⟩ := G.gluing_surjective 0
    have hpos1 := (hM_loc r₀).dotProduct_mulVec_pos (x := Pi.single i₀ (1 : ℝ))
      (fun h0 ↦ by have := congrFun h0 i₀; simp at this)
    have hpos2 := (hM_cal r₀).dotProduct_mulVec_pos (x := Pi.single i₀ (1 : ℝ))
      (fun h0 ↦ by have := congrFun h0 i₀; simp at this)
    simp only [star_trivial] at hpos1 hpos2
    exact pos_of_mul_pos_left (lt_of_lt_of_le hpos1 (hprec_equiv r₀ (Pi.single i₀ 1)).2) hpos2.le
  let C₀ : ℝ := Real.sqrt (γ₂ / (c₁ * γ₁))
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (by positivity)
  have hC₀_sq : C₀ ^ 2 = γ₂ / (c₁ * γ₁) := Real.sq_sqrt (by positivity)
  have hlo : ∀ u : Fin globalNumDof → ℝ,
      (c₁ * γ₁ / γ₂) * dotProduct u (M *ᵥ u) ≤
        dotProduct u
          ((M * Matrix.additiveSchwarzMatrix (patchRestrictionMatrix G) M_cal M) *ᵥ u) := by
    intro u
    have hinv := Matrix.inv_sq_mul_dotProduct_le_additiveSchwarzMatrix
      (R := patchRestrictionMatrix G) (Btilde := M_cal) (B := M) hM hM_cal hC₀_pos
      (fun x ↦ by
        let w : ∀ r : Fin numPatches, Fin (localNumDof r) → ℝ :=
          fun r i ↦ x (G.gluing r i) / (G.multiplicity (G.gluing r i) : ℝ)
        refine ⟨w, partition_of_unity_decomp G x, ?_⟩
        have hsum_le : ∑ r : Fin numPatches, dotProduct (w r) (M_cal r *ᵥ w r) ≤
            (γ₂ / (c₁ * γ₁)) * ∑ r : Fin numPatches,
              dotProduct (patchRestrictionMatrix G r *ᵥ x)
                (M_loc r *ᵥ (patchRestrictionMatrix G r *ᵥ x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h1 : dotProduct (w r) (M_cal r *ᵥ w r) ≤
              c₁⁻¹ * dotProduct (w r) (M_loc r *ᵥ w r) := by
            have := mul_le_mul_of_nonneg_left (hprec_equiv r (w r)).1 (inv_nonneg.mpr hc₁.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at this
          have h2 : dotProduct (w r) (M_loc r *ᵥ w r) ≤
              γ₂ * ∑ i, (patchRestrictionMatrix G r *ᵥ x) i ^ 2 * M_loc r i i := by
            refine (hriesz_loc r (w r)).2.trans
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hγ₂.le)
            refine mul_le_mul_of_nonneg_right ?_ (hM_ii_pos r i).le
            simp only [w, patchRestrictionMatrix_mulVec_apply, div_pow]
            have hm_ge1 : (1 : ℝ) ≤ (G.multiplicity (G.gluing r i) : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (G.multiplicity (G.gluing r i) : ℝ) :=
                Nat.one_le_cast.mpr (G.one_le_multiplicity _)
              nlinarith
            exact div_le_self (sq_nonneg _) hm_ge1
          have h3 : ∑ i, (patchRestrictionMatrix G r *ᵥ x) i ^ 2 * M_loc r i i ≤
              γ₁⁻¹ * dotProduct (patchRestrictionMatrix G r *ᵥ x)
                (M_loc r *ᵥ (patchRestrictionMatrix G r *ᵥ x)) := by
            have := mul_le_mul_of_nonneg_left
              (hriesz_loc r (patchRestrictionMatrix G r *ᵥ x)).1 (inv_nonneg.mpr hγ₁.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hγ₁.ne', one_mul] at this
          calc dotProduct (w r) (M_cal r *ᵥ w r)
              ≤ c₁⁻¹ * dotProduct (w r) (M_loc r *ᵥ w r) := h1
            _ ≤ c₁⁻¹ * (γ₂ * ∑ i, (patchRestrictionMatrix G r *ᵥ x) i ^ 2 * M_loc r i i) :=
                  mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc₁.le)
            _ ≤ c₁⁻¹ * (γ₂ * (γ₁⁻¹ * dotProduct (patchRestrictionMatrix G r *ᵥ x)
                  (M_loc r *ᵥ (patchRestrictionMatrix G r *ᵥ x)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hγ₂.le)
                    (inv_nonneg.mpr hc₁.le)
            _ = (γ₂ / (c₁ * γ₁)) * dotProduct (patchRestrictionMatrix G r *ᵥ x)
                  (M_loc r *ᵥ (patchRestrictionMatrix G r *ᵥ x)) := by ring
        rwa [hC₀_sq, dotProduct_mulVec_multiPatchMassMatrix G M_loc x]) u
    have hcoeff : C₀⁻¹ ^ 2 = c₁ * γ₁ / γ₂ := by
      rw [inv_pow, hC₀_sq, inv_div]
    rwa [hcoeff] at hinv
  let C_up : ℝ := (γ₂ * ρ_diag * c₂ / γ₁) * (G.maxAdjPatches : ℝ) ^ 2
  have hC_up_nonneg : 0 ≤ C_up := by positivity
  have hhi : ∀ u : Fin globalNumDof → ℝ,
      dotProduct u ((M * Matrix.additiveSchwarzMatrix (patchRestrictionMatrix G) M_cal M) *ᵥ u) ≤
        C_up * dotProduct u (M *ᵥ u) := by
    intro u
    let z : ∀ r : Fin numPatches, Fin (localNumDof r) → ℝ :=
      fun r ↦ (M_cal r)⁻¹ *ᵥ (patchRestrictionMatrix G r *ᵥ (M *ᵥ u))
    have hS_eq : dotProduct u
        ((M * Matrix.additiveSchwarzMatrix (patchRestrictionMatrix G) M_cal M) *ᵥ u) =
        ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := by
      rw [Matrix.additiveSchwarzMatrix_def, Matrix.additiveSchwarzPrecondInv_def,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hM_cal r).isUnit
      have hz_mul : M_cal r *ᵥ z r = patchRestrictionMatrix G r *ᵥ (M *ᵥ u) := by
        dsimp only [z]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      have hterm :
          (M * ((patchRestrictionMatrix G r)ᵀ * (M_cal r)⁻¹ *
            patchRestrictionMatrix G r * M)) *ᵥ u =
            M *ᵥ ((patchRestrictionMatrix G r)ᵀ *ᵥ z r) := by
        simp only [z, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hterm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.isHermitian.isSymm.eq,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        ← hz_mul, dotProduct_comm]
    have hsum_nonneg : 0 ≤ ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) :=
      Finset.sum_nonneg fun r _ ↦ by
        simpa [star_trivial] using (hM_cal r).posSemidef.dotProduct_mulVec_nonneg (z r)
    let y : ∀ s : Fin numPatches, Fin (localNumDof s) → ℝ :=
      fun s ↦ ∑ r : Fin numPatches,
        patchRestrictionMatrix G s *ᵥ ((patchRestrictionMatrix G r)ᵀ *ᵥ z r)
    have hcross_eq : ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) =
        ∑ s : Fin numPatches, dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) := by
      have h1 : ∀ r, dotProduct (z r) (M_cal r *ᵥ z r) =
          dotProduct ((patchRestrictionMatrix G r)ᵀ *ᵥ z r) (M *ᵥ u) := fun r ↦ by
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hM_cal r).isUnit
        have hz_mul : M_cal r *ᵥ z r = patchRestrictionMatrix G r *ᵥ (M *ᵥ u) := by
          dsimp only [z]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        rw [hz_mul, Matrix.dotProduct_mulVec,
          ← Matrix.transpose_transpose (patchRestrictionMatrix G r), Matrix.vecMul_transpose,
          Matrix.transpose_transpose]
      simp_rw [h1]
      dsimp only [M, multiPatchMassMatrix]
      simp_rw [Matrix.sum_mulVec, dotProduct_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [y, sum_dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hcs_patch : (∑ s : Fin numPatches,
        dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) ^ 2 ≤
        (∑ s : Fin numPatches, dotProduct (y s) (M_loc s *ᵥ y s)) *
          (∑ s : Fin numPatches, dotProduct (patchRestrictionMatrix G s *ᵥ u)
            (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) := by
      have hpt : ∀ s, |dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))| ≤
          Real.sqrt (dotProduct (y s) (M_loc s *ᵥ y s)) *
            Real.sqrt (dotProduct (patchRestrictionMatrix G s *ᵥ u)
              (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) := by
        intro s
        have hpos1 : 0 ≤ dotProduct (y s) (M_loc s *ᵥ y s) := by
          simpa [star_trivial] using (hM_loc s).posSemidef.dotProduct_mulVec_nonneg (y s)
        have hpos2 : 0 ≤ dotProduct (patchRestrictionMatrix G s *ᵥ u)
            (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) := by
          simpa [star_trivial] using
            (hM_loc s).posSemidef.dotProduct_mulVec_nonneg (patchRestrictionMatrix G s *ᵥ u)
        have hquad : ∀ t : ℝ, 0 ≤ dotProduct (y s + t • (patchRestrictionMatrix G s *ᵥ u))
            (M_loc s *ᵥ (y s + t • (patchRestrictionMatrix G s *ᵥ u))) := fun t ↦ by
          simpa [star_trivial] using (hM_loc s).posSemidef.dotProduct_mulVec_nonneg
            (y s + t • (patchRestrictionMatrix G s *ᵥ u))
        have hsym_s : ∀ a b, dotProduct a (M_loc s *ᵥ b) = dotProduct b (M_loc s *ᵥ a) :=
          fun _ _ ↦ (hM_loc s).isHermitian.isSymm.dotProduct_mulVec_comm
        have hcs_sq : (dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) ^ 2 ≤
            dotProduct (y s) (M_loc s *ᵥ y s) *
              dotProduct (patchRestrictionMatrix G s *ᵥ u)
                (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) := by
          by_cases h0 : dotProduct (patchRestrictionMatrix G s *ᵥ u)
              (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) = 0
          · have hxy0 : dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) = 0 := by
              by_contra hne
              have hq := hquad (-(dotProduct (y s) (M_loc s *ᵥ y s) + 1) /
                (2 * dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))))
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
                dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_s _ (y s), h0] at hq
              have hdiv : 2 * (-(dotProduct (y s) (M_loc s *ᵥ y s) + 1) /
                  (2 * dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)))) *
                  dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) =
                  -(dotProduct (y s) (M_loc s *ᵥ y s) + 1) := by
                field_simp [hne]
              linarith
            rw [hxy0, h0, mul_zero, zero_pow two_ne_zero]
          · have hp : 0 < dotProduct (patchRestrictionMatrix G s *ᵥ u)
                (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) :=
              lt_of_le_of_ne hpos2 (Ne.symm h0)
            have hq := hquad (-dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) /
              dotProduct (patchRestrictionMatrix G s *ᵥ u)
                (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)))
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
              dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_s _ (y s)] at hq
            have hm := mul_nonneg hq hp.le
            have hident : (dotProduct (y s) (M_loc s *ᵥ y s) +
                2 * (-dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) /
                  dotProduct (patchRestrictionMatrix G s *ᵥ u)
                    (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) *
                  dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) +
                (-dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) /
                  dotProduct (patchRestrictionMatrix G s *ᵥ u)
                    (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) ^ 2 *
                  dotProduct (patchRestrictionMatrix G s *ᵥ u)
                    (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) *
                dotProduct (patchRestrictionMatrix G s *ᵥ u)
                  (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) =
                dotProduct (y s) (M_loc s *ᵥ y s) *
                  dotProduct (patchRestrictionMatrix G s *ᵥ u)
                    (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)) -
                (dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) ^ 2 := by
              field_simp [hp.ne']; ring
            linarith
        rw [← Real.sqrt_mul hpos1, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcs_sq
      have habs_le : |∑ s : Fin numPatches,
          dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))| ≤
          ∑ s : Fin numPatches,
            Real.sqrt (dotProduct (y s) (M_loc s *ᵥ y s)) *
              Real.sqrt (dotProduct (patchRestrictionMatrix G s *ᵥ u)
                (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ hpt s)
      have hsq1 : (∑ s : Fin numPatches,
          dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) ^ 2 ≤
          (∑ s : Fin numPatches,
            Real.sqrt (dotProduct (y s) (M_loc s *ᵥ y s)) *
              Real.sqrt (dotProduct (patchRestrictionMatrix G s *ᵥ u)
                (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u)))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin numPatches))
        (fun s ↦ Real.sqrt (dotProduct (y s) (M_loc s *ᵥ y s)))
        (fun s ↦ Real.sqrt (dotProduct (patchRestrictionMatrix G s *ᵥ u)
          (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))))
      rw [Finset.sum_congr rfl (fun s _ ↦ Real.sq_sqrt (by
          simpa [star_trivial] using (hM_loc s).posSemidef.dotProduct_mulVec_nonneg (y s))),
        Finset.sum_congr rfl (fun s _ ↦ Real.sq_sqrt (by
          simpa [star_trivial] using
            (hM_loc s).posSemidef.dotProduct_mulVec_nonneg (patchRestrictionMatrix G s *ᵥ u)))]
        at hcs2
      exact hsq1.trans hcs2
    have hy_bound : ∑ s : Fin numPatches, dotProduct (y s) (M_loc s *ᵥ y s) ≤
        C_up * ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := by
      have hy_entry : ∀ s (j : Fin (localNumDof s)),
          y s j = ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 := by
        intro s j
        simp only [y, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          patchRestrictionMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, MultiPatchGluing.patchPairs_def]
        have hsig := Fintype.sum_sigma (f := fun p : Σ c : Fin numPatches, Fin (localNumDof c) ↦
          if G.gluing p.1 p.2 = G.gluing s j then z p.1 p.2 else 0)
        rw [← hsig, ← Finset.sum_filter]
      have hy_sq_le : ∀ s (j : Fin (localNumDof s)),
          y s j ^ 2 * M_loc s j j ≤
            (G.maxAdjPatches : ℝ) * ρ_diag *
              ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2 := by
        intro s j
        rw [hy_entry s j]
        have hcs_loc : (∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2) ^ 2 ≤
            ((G.patchPairs (G.gluing s j)).card : ℝ) *
              ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (G.patchPairs (G.gluing s j))
            (fun _ ↦ (1 : ℝ)) (fun p ↦ z p.1 p.2)
        have hcard_le : ((G.patchPairs (G.gluing s j)).card : ℝ) ≤ (G.maxAdjPatches : ℝ) :=
          Nat.cast_le.mpr (G.multiplicity_le_maxAdjPatches _)
        calc (∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2) ^ 2 * M_loc s j j
            ≤ (((G.patchPairs (G.gluing s j)).card : ℝ) *
                ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2) * M_loc s j j :=
              mul_le_mul_of_nonneg_right hcs_loc (hM_ii_pos s j).le
          _ ≤ ((G.maxAdjPatches : ℝ) *
                ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2) * M_loc s j j :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
                (hM_ii_pos s j).le
          _ = (G.maxAdjPatches : ℝ) *
                ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2 * M_loc s j j := by
              rw [mul_assoc, Finset.sum_mul]
          _ ≤ (G.maxAdjPatches : ℝ) *
                ∑ p ∈ G.patchPairs (G.gluing s j),
                  z p.1 p.2 ^ 2 * (ρ_diag * M_loc p.1 p.2 p.2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_)
                (Nat.cast_nonneg _)
              have hgl : G.gluing p.1 p.2 = G.gluing s j := (Finset.mem_filter.mp hp).2
              exact mul_le_mul_of_nonneg_left (hiface_diag p.1 s p.2 j hgl) (sq_nonneg _)
          _ = (G.maxAdjPatches : ℝ) * ρ_diag *
                ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2 := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hsum_double : ∑ s : Fin numPatches, ∑ j : Fin (localNumDof s),
          y s j ^ 2 * M_loc s j j ≤
          (G.maxAdjPatches : ℝ) ^ 2 * ρ_diag *
            ∑ r : Fin numPatches, ∑ i : Fin (localNumDof r), z r i ^ 2 * M_loc r i i := by
        calc ∑ s : Fin numPatches, ∑ j : Fin (localNumDof s), y s j ^ 2 * M_loc s j j
            ≤ ∑ s : Fin numPatches, ∑ j : Fin (localNumDof s),
                (G.maxAdjPatches : ℝ) * ρ_diag *
                  ∑ p ∈ G.patchPairs (G.gluing s j), z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2 :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦ hy_sq_le s j
          _ = (G.maxAdjPatches : ℝ) * ρ_diag *
                ∑ q : Σ s : Fin numPatches, Fin (localNumDof s),
                  ∑ p ∈ G.patchPairs (G.gluing q.1 q.2), z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2 := by
              simp_rw [← Finset.mul_sum]
              have hsig := Fintype.sum_sigma
                (f := fun q : Σ s : Fin numPatches, Fin (localNumDof s) ↦
                  ∑ p ∈ G.patchPairs (G.gluing q.1 q.2), z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2)
              rw [← hsig]
          _ = (G.maxAdjPatches : ℝ) * ρ_diag *
                ∑ p : Σ r : Fin numPatches, Fin (localNumDof r),
                  ((G.patchPairs (G.gluing p.1 p.2)).card : ℝ) *
                    (z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2) := by
              congr 1
              simp only [MultiPatchGluing.patchPairs_def, Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have heq_if : ∀ q : Σ s : Fin numPatches, Fin (localNumDof s),
                  (if G.gluing p.1 p.2 = G.gluing q.1 q.2 then
                    z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2 else 0) =
                  (if G.gluing q.1 q.2 = G.gluing p.1 p.2 then
                    z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2 else 0) := fun q ↦ by
                split_ifs with h1 h2 h2
                · rfl
                · exact absurd h1.symm h2
                · exact absurd h2.symm h1
                · rfl
              simp_rw [heq_if, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (G.maxAdjPatches : ℝ) * ρ_diag *
                ∑ p : Σ r : Fin numPatches, Fin (localNumDof r),
                  (G.maxAdjPatches : ℝ) * (z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (G.multiplicity_le_maxAdjPatches _))
                (mul_nonneg (sq_nonneg _) (hM_ii_pos p.1 p.2).le)
          _ = (G.maxAdjPatches : ℝ) ^ 2 * ρ_diag *
                ∑ r : Fin numPatches, ∑ i : Fin (localNumDof r), z r i ^ 2 * M_loc r i i := by
              have hsig := Fintype.sum_sigma
                (f := fun p : Σ r : Fin numPatches, Fin (localNumDof r) ↦
                  z p.1 p.2 ^ 2 * M_loc p.1 p.2 p.2)
              rw [← hsig, ← Finset.mul_sum]
              ring
      calc ∑ s : Fin numPatches, dotProduct (y s) (M_loc s *ᵥ y s)
          ≤ ∑ s : Fin numPatches, γ₂ * ∑ j, y s j ^ 2 * M_loc s j j :=
            Finset.sum_le_sum fun s _ ↦ (hriesz_loc s (y s)).2
        _ = γ₂ * ∑ s : Fin numPatches, ∑ j, y s j ^ 2 * M_loc s j j := by rw [Finset.mul_sum]
        _ ≤ γ₂ * ((G.maxAdjPatches : ℝ) ^ 2 * ρ_diag *
              ∑ r : Fin numPatches, ∑ i, z r i ^ 2 * M_loc r i i) :=
            mul_le_mul_of_nonneg_left hsum_double hγ₂.le
        _ ≤ γ₂ * ((G.maxAdjPatches : ℝ) ^ 2 * ρ_diag *
              ∑ r : Fin numPatches, γ₁⁻¹ * dotProduct (z r) (M_loc r *ᵥ z r)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)) hγ₂.le
            have := mul_le_mul_of_nonneg_left (hriesz_loc r (z r)).1 (inv_nonneg.mpr hγ₁.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hγ₁.ne', one_mul] at this
        _ ≤ γ₂ * ((G.maxAdjPatches : ℝ) ^ 2 * ρ_diag *
              ∑ r : Fin numPatches, γ₁⁻¹ * (c₂ * dotProduct (z r) (M_cal r *ᵥ z r))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                (hprec_equiv r (z r)).2 (inv_nonneg.mpr hγ₁.le)) (by positivity)) hγ₂.le
        _ = C_up * ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := by
            have : ∑ r : Fin numPatches, γ₁⁻¹ * (c₂ * dotProduct (z r) (M_cal r *ᵥ z r)) =
                (γ₁⁻¹ * c₂) * ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [this]; dsimp only [C_up]; ring
    rw [hS_eq]
    by_cases hsum0 : ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) = 0
    · rw [hsum0]
      exact mul_nonneg hC_up_nonneg
        (by simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u)
    · have hsum_pos : 0 < ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) :=
        lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0)
      have hsq_le : (∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r)) ^ 2 ≤
          (C_up * dotProduct u (M *ᵥ u)) *
            ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := by
        calc (∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r)) ^ 2
            = (∑ s : Fin numPatches,
                dotProduct (y s) (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) ^ 2 := by
              rw [hcross_eq]
          _ ≤ (∑ s : Fin numPatches, dotProduct (y s) (M_loc s *ᵥ y s)) *
                (∑ s : Fin numPatches, dotProduct (patchRestrictionMatrix G s *ᵥ u)
                  (M_loc s *ᵥ (patchRestrictionMatrix G s *ᵥ u))) := hcs_patch
          _ ≤ (C_up * ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r)) *
                dotProduct u (M *ᵥ u) := by
              rw [← dotProduct_mulVec_multiPatchMassMatrix G M_loc u]
              exact mul_le_mul_of_nonneg_right hy_bound
                (by simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u)
          _ = (C_up * dotProduct u (M *ᵥ u)) *
                ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := by ring
      have hsq_eq : (∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r)) ^ 2 =
          (∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r)) *
            ∑ r : Fin numPatches, dotProduct (z r) (M_cal r *ᵥ z r) := sq _
      rw [hsq_eq] at hsq_le
      exact le_of_mul_le_mul_right hsq_le hsum_pos
  have hsym_cal : ∀ r, (M_cal r).IsSymm := fun r ↦ (hM_cal r).isHermitian.isSymm
  have hc_min_pos : 0 < c₁ * γ₁ / γ₂ := by positivity
  refine ⟨Matrix.posDef_additiveSchwarzSymmMatrix hM hsym_cal hc_min_pos hlo, ?_⟩
  refine (Matrix.spectralCond_additiveSchwarzSymmMatrix_le hM hsym_cal hc_min_pos hlo hhi).trans_eq
    ?_
  dsimp only [C_up]
  field_simp [hc₁.ne', hγ₁.ne', hγ₂.ne']

/-! ### 3. Kronecker Factorization and $O(N_{\mathrm{dof}})$ Application Cost -/

/-- Explicit inverse of the 2D Kronecker-factored single-patch mass preconditioner:
$\boldsymbol{\mathcal{M}}^{-1} = \mathbf{D}^{-1/2} \widehat{\mathbf{D}}^{1/2}
(\widehat{\mathbf{M}}_1^{-1} \otimes_K \widehat{\mathbf{M}}_2^{-1})
\widehat{\mathbf{D}}^{1/2} \mathbf{D}^{-1/2}$ (`Explicitrev4.tex`, Section 5.6). -/
noncomputable def singlePatchPrecondInv2D {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (M_hat₁ : Matrix ι₁ ι₁ ℝ) (M_hat₂ : Matrix ι₂ ι₂ ℝ)
    (M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ :=
  let S_inv := diagInvSqrtMatrix M * diagSqrtMatrix (M_hat₁ ⊗ₖ M_hat₂)
  S_inv * (M_hat₁⁻¹ ⊗ₖ M_hat₂⁻¹) * S_invᵀ

private lemma singlePatchPrecond_mul_diagInvKron {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Mh Mh_inv M : Matrix ι ι ℝ} (hMh : Mh.PosDef) (hM : M.PosDef) (hinv : Mh * Mh_inv = 1) :
    singlePatchPrecond Mh M *
      ((diagInvSqrtMatrix M * diagSqrtMatrix Mh) * Mh_inv *
        (diagInvSqrtMatrix M * diagSqrtMatrix Mh)ᵀ) = 1 := by
  have hM_ii : ∀ i, 0 < M i i := fun i ↦ by
    simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using
      hM.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
        (fun h0 ↦ by have := congrFun h0 i; simp at this)
  have hMh_ii : ∀ i, 0 < Mh i i := fun i ↦ by
    simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using
      hMh.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
        (fun h0 ↦ by have := congrFun h0 i; simp at this)
  let S := diagSqrtMatrix M * diagInvSqrtMatrix Mh
  let S_inv := diagInvSqrtMatrix M * diagSqrtMatrix Mh
  have hS_entry : ∀ i j,
      S i j = if i = j then Real.sqrt (M i i) * (Real.sqrt (Mh i i))⁻¹ else 0 := by
    intro i j
    simp only [S, Matrix.mul_apply, diagSqrtMatrix_apply, diagInvSqrtMatrix_apply, ite_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  have hSinv_entry : ∀ i j,
      S_inv i j = if i = j then (Real.sqrt (M i i))⁻¹ * Real.sqrt (Mh i i) else 0 := by
    intro i j
    simp only [S_inv, Matrix.mul_apply, diagSqrtMatrix_apply, diagInvSqrtMatrix_apply, ite_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  have hST_Sinv : Sᵀ * S_inv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS_entry, hSinv_entry, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, ite_mul, zero_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hMi : Real.sqrt (M i i) ≠ 0 := (Real.sqrt_pos.mpr (hM_ii i)).ne'
        have hMhi : Real.sqrt (Mh i i) ≠ 0 := (Real.sqrt_pos.mpr (hMh_ii i)).ne'
        field_simp [hMi, hMhi]
      · simp [hij, Ne.symm hij]
    · intro x _ hxj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hS_SinvT : S * S_invᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS_entry, hSinv_entry, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, ite_mul, zero_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hMi : Real.sqrt (M i i) ≠ 0 := (Real.sqrt_pos.mpr (hM_ii i)).ne'
        have hMhi : Real.sqrt (Mh i i) ≠ 0 := (Real.sqrt_pos.mpr (hMh_ii i)).ne'
        field_simp [hMi, hMhi]
      · simp [hij]
    · intro x _ hxj
      rw [mul_comm, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxj, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [singlePatchPrecond_def Mh M]
  change (S * Mh * Sᵀ) * (S_inv * Mh_inv * S_invᵀ) = 1
  calc (S * Mh * Sᵀ) * (S_inv * Mh_inv * S_invᵀ)
      = S * Mh * (Sᵀ * S_inv) * Mh_inv * S_invᵀ := by
          simp only [Matrix.mul_assoc]
    _ = S * (Mh * Mh_inv) * S_invᵀ := by
          rw [hST_Sinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = S * S_invᵀ := by
          rw [hinv, Matrix.mul_one]
    _ = 1 := hS_SinvT

/-- Exact right-inverse property
$\boldsymbol{\mathcal{M}} \boldsymbol{\mathcal{M}}^{-1} = \mathbf{I}$
for the 2D Kronecker-factored single-patch preconditioner. -/
theorem singlePatchPrecond2D_mul_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {M_hat₁ : Matrix ι₁ ι₁ ℝ} {M_hat₂ : Matrix ι₂ ι₂ ℝ} {M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ}
    (h₁ : M_hat₁.PosDef) (h₂ : M_hat₂.PosDef) (hM : M.PosDef) :
    singlePatchPrecond (M_hat₁ ⊗ₖ M_hat₂) M * singlePatchPrecondInv2D M_hat₁ M_hat₂ M = 1 := by
  have hdet₁ := (Matrix.isUnit_iff_isUnit_det _).mp h₁.isUnit
  have hdet₂ := (Matrix.isUnit_iff_isUnit_det _).mp h₂.isUnit
  have hkron : (M_hat₁ ⊗ₖ M_hat₂) * (M_hat₁⁻¹ ⊗ₖ M_hat₂⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet₁,
      Matrix.mul_nonsing_inv _ hdet₂, Matrix.one_kronecker_one]
  exact singlePatchPrecond_mul_diagInvKron (h₁.kronecker h₂) hM hkron

/-- Explicit inverse of the 3D Kronecker-factored single-patch mass preconditioner:
$\boldsymbol{\mathcal{M}}^{-1} = \mathbf{D}^{-1/2} \widehat{\mathbf{D}}^{1/2}
((\widehat{\mathbf{M}}_1^{-1} \otimes_K \widehat{\mathbf{M}}_2^{-1}) \otimes_K
\widehat{\mathbf{M}}_3^{-1}) \widehat{\mathbf{D}}^{1/2} \mathbf{D}^{-1/2}$
(`Explicitrev4.tex`, Section 5.6). -/
noncomputable def singlePatchPrecondInv3D {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (M_hat₁ : Matrix ι₁ ι₁ ℝ) (M_hat₂ : Matrix ι₂ ι₂ ℝ) (M_hat₃ : Matrix ι₃ ι₃ ℝ)
    (M : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℝ) :
    Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℝ :=
  let S_inv := diagInvSqrtMatrix M * diagSqrtMatrix ((M_hat₁ ⊗ₖ M_hat₂) ⊗ₖ M_hat₃)
  S_inv * ((M_hat₁⁻¹ ⊗ₖ M_hat₂⁻¹) ⊗ₖ M_hat₃⁻¹) * S_invᵀ

/-- Exact right-inverse property
$\boldsymbol{\mathcal{M}} \boldsymbol{\mathcal{M}}^{-1} = \mathbf{I}$
for the 3D Kronecker-factored single-patch preconditioner. -/
theorem singlePatchPrecond3D_mul_inv {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {M_hat₁ : Matrix ι₁ ι₁ ℝ} {M_hat₂ : Matrix ι₂ ι₂ ℝ} {M_hat₃ : Matrix ι₃ ι₃ ℝ}
    {M : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℝ}
    (h₁ : M_hat₁.PosDef) (h₂ : M_hat₂.PosDef) (h₃ : M_hat₃.PosDef) (hM : M.PosDef) :
    singlePatchPrecond ((M_hat₁ ⊗ₖ M_hat₂) ⊗ₖ M_hat₃) M *
      singlePatchPrecondInv3D M_hat₁ M_hat₂ M_hat₃ M = 1 := by
  have hdet₁ := (Matrix.isUnit_iff_isUnit_det _).mp h₁.isUnit
  have hdet₂ := (Matrix.isUnit_iff_isUnit_det _).mp h₂.isUnit
  have hdet₃ := (Matrix.isUnit_iff_isUnit_det _).mp h₃.isUnit
  have hkron : ((M_hat₁ ⊗ₖ M_hat₂) ⊗ₖ M_hat₃) * ((M_hat₁⁻¹ ⊗ₖ M_hat₂⁻¹) ⊗ₖ M_hat₃⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv _ hdet₁, Matrix.mul_nonsing_inv _ hdet₂,
      Matrix.mul_nonsing_inv _ hdet₃, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  exact singlePatchPrecond_mul_diagInvKron ((h₁.kronecker h₂).kronecker h₃) hM hkron

/-- Floating-point operation count for applying a $d$-dimensional Kronecker-factored
single-patch preconditioner $\boldsymbol{\mathcal{M}}^{-1}$ on a tensor grid of size
$\prod_{k=1}^d m_k$ and spline degree $p$ (`Explicitrev4.tex`, Section 5.6). -/
def singlePatchApplyFlops (d : ℕ) (m : Fin d → ℕ) (p : ℕ) : ℕ :=
  2 * (∏ k : Fin d, m k) + d * ((4 * p + 3) * (∏ k : Fin d, m k))

/-- **Linear $O(N_{\mathrm{dof}})$ application cost** of the single-patch preconditioner
(`Explicitrev4.tex`, line 950). -/
theorem singlePatchApplyFlops_le_linear (d : ℕ) (m : Fin d → ℕ) (p : ℕ) :
    singlePatchApplyFlops d m p ≤ (2 + d * (4 * p + 3)) * (∏ k : Fin d, m k) := by
  simp only [singlePatchApplyFlops]
  ring_nf
  exact le_rfl

/-- Floating-point operation count for applying the multi-patch additive Schwarz preconditioner
$\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1}$ (`Explicitrev4.tex`, line 952). -/
def multiPatchApplyFlops {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}
    (G : MultiPatchGluing numPatches localNumDof globalNumDof) (d p : ℕ) : ℕ :=
  ∑ r : Fin numPatches,
    (2 * (G.patchGlobalIndices r).card + (2 + d * (4 * p + 3)) * (G.patchGlobalIndices r).card)

/-- **Linear $O(N_{\mathrm{dof}})$ application cost** of the multi-patch additive Schwarz
preconditioner (`Explicitrev4.tex`, line 952):
$\mathrm{flops}(\boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1}) \le
N_{\mathrm{adj}} (4 + d(4p + 3)) N_{\mathrm{dof}}$. -/
theorem multiPatchApplyFlops_le_linear {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (G : MultiPatchGluing numPatches localNumDof globalNumDof) (d p : ℕ) :
    multiPatchApplyFlops G d p ≤ G.maxAdjPatches * (4 + d * (4 * p + 3)) * globalNumDof := by
  have hsum : multiPatchApplyFlops G d p =
      (4 + d * (4 * p + 3)) * ∑ r : Fin numPatches, localNumDof r := by
    simp only [multiPatchApplyFlops, G.card_patchGlobalIndices, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]
  calc (4 + d * (4 * p + 3)) * ∑ r : Fin numPatches, localNumDof r
      ≤ (4 + d * (4 * p + 3)) * (G.maxAdjPatches * globalNumDof) :=
        Nat.mul_le_mul_left _ G.sum_localNumDof_le_maxAdjPatches_mul
    _ = G.maxAdjPatches * (4 + d * (4 * p + 3)) * globalNumDof := by ring

/-! ### 4. Section 6 Manufactured Analytical Solutions and Source Discrepancy Witness -/

private lemma deriv_sin_mul (a x : ℝ) :
    deriv (fun y : ℝ ↦ Real.sin (a * y)) x = a * Real.cos (a * x) := by
  have h : HasDerivAt (fun y : ℝ ↦ Real.sin (a * y)) (Real.cos (a * x) * (a * 1)) x :=
    (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  simpa [mul_comm] using h.deriv

private lemma deriv_cos_mul (a x : ℝ) :
    deriv (fun y : ℝ ↦ Real.cos (a * y)) x = -a * Real.sin (a * x) := by
  have h : HasDerivAt (fun y : ℝ ↦ Real.cos (a * y)) (-Real.sin (a * x) * (a * 1)) x :=
    (Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  simpa [mul_comm, neg_mul] using h.deriv

private lemma differentiable_sin_mul (a : ℝ) :
    Differentiable ℝ (fun z : ℝ ↦ Real.sin (a * z)) :=
  Real.differentiable_sin.comp (differentiable_id.const_mul a)

private lemma differentiable_cos_mul (a : ℝ) :
    Differentiable ℝ (fun z : ℝ ↦ Real.cos (a * z)) :=
  Real.differentiable_cos.comp (differentiable_id.const_mul a)

private lemma differentiable_deriv_sin_mul (a : ℝ) :
    Differentiable ℝ (deriv fun z : ℝ ↦ Real.sin (a * z)) := by
  have heq : (deriv fun z : ℝ ↦ Real.sin (a * z)) = fun z : ℝ ↦ a * Real.cos (a * z) := by
    ext z; exact deriv_sin_mul a z
  rw [heq]; exact (differentiable_cos_mul a).const_mul a

private lemma differentiable_deriv_cos_mul (a : ℝ) :
    Differentiable ℝ (deriv fun z : ℝ ↦ Real.cos (a * z)) := by
  have heq : (deriv fun z : ℝ ↦ Real.cos (a * z)) = fun z : ℝ ↦ -a * Real.sin (a * z) := by
    ext z; exact deriv_cos_mul a z
  rw [heq]; exact (differentiable_sin_mul a).const_mul (-a)

private lemma iteratedDeriv_two_sin_mul (a : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ Real.sin (a * x)) = fun x : ℝ ↦ -(a ^ 2) * Real.sin (a * x) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y : ℝ ↦ Real.sin (a * y)) = fun y : ℝ ↦ a * Real.cos (a * y) := by
    ext y; exact deriv_sin_mul a y
  rw [hd1, deriv_const_mul a (differentiable_cos_mul a x), deriv_cos_mul a x]
  ring

private lemma iteratedDeriv_two_cos_mul (a : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ Real.cos (a * x)) = fun x : ℝ ↦ -(a ^ 2) * Real.cos (a * x) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y : ℝ ↦ Real.cos (a * y)) = fun y : ℝ ↦ -a * Real.sin (a * y) := by
    ext y; exact deriv_cos_mul a y
  rw [hd1, deriv_const_mul (-a) (differentiable_sin_mul a x), deriv_sin_mul a x]
  ring

private lemma iteratedDeriv_two_cos_add_sin_mul (b : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.cos (b * s) + Real.sin (b * s)) =
      fun s : ℝ ↦ -(b ^ 2) * (Real.cos (b * s) + Real.sin (b * s)) := by
  ext s
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y : ℝ ↦ Real.cos (b * y) + Real.sin (b * y)) =
      fun y : ℝ ↦ -b * Real.sin (b * y) + b * Real.cos (b * y) := by
    ext y
    rw [deriv_fun_add (differentiable_cos_mul b y) (differentiable_sin_mul b y),
      deriv_cos_mul b y, deriv_sin_mul b y]
  rw [hd1, deriv_fun_add ((differentiable_sin_mul b).const_mul (-b) s)
      ((differentiable_cos_mul b).const_mul b s),
    deriv_const_mul (-b) (differentiable_sin_mul b s),
    deriv_const_mul b (differentiable_cos_mul b s),
    deriv_sin_mul b s, deriv_cos_mul b s]
  ring

private lemma iteratedDeriv_two_const_mul (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c * f y) x = c * iteratedDeriv 2 f x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y := by
    ext y; exact deriv_const_mul c (hf y)
  rw [hd1, deriv_const_mul c (hdf x)]

private lemma iteratedDeriv_two_mul_const (f : ℝ → ℝ) (c : ℝ) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f y * c) x = iteratedDeriv 2 f x * c := by
  have heq : (fun y ↦ f y * c) = fun y ↦ c * f y := by ext y; ring
  rw [heq, iteratedDeriv_two_const_mul c f hf hdf x, mul_comm]

private lemma iteratedDeriv_two_const_mul_cos_add_sin_mul (c b t : ℝ) :
    iteratedDeriv 2 (fun s ↦ c * (Real.cos (b * s) + Real.sin (b * s))) t =
      -(b ^ 2) * (c * (Real.cos (b * t) + Real.sin (b * t))) := by
  have hsum_d : Differentiable ℝ (fun s ↦ Real.cos (b * s) + Real.sin (b * s)) :=
    (differentiable_cos_mul b).add (differentiable_sin_mul b)
  have hdsum_d : Differentiable ℝ (deriv fun s ↦ Real.cos (b * s) + Real.sin (b * s)) := by
    have heq : (deriv fun s ↦ Real.cos (b * s) + Real.sin (b * s)) =
        fun s ↦ -b * Real.sin (b * s) + b * Real.cos (b * s) := by
      ext s; rw [deriv_fun_add (differentiable_cos_mul b s) (differentiable_sin_mul b s),
        deriv_cos_mul b s, deriv_sin_mul b s]
    rw [heq]; exact ((differentiable_sin_mul b).const_mul (-b)).add
      ((differentiable_cos_mul b).const_mul b)
  rw [iteratedDeriv_two_const_mul _ _ hsum_d hdsum_d, iteratedDeriv_two_cos_add_sin_mul]
  ring

/-- Manufactured 2D wave solution $u(x, y, t) = \sin(10\pi x)\sin(10\pi y)
(\cos(10\sqrt{2}\pi t) + \sin(10\sqrt{2}\pi t))$ (`Explicitrev4.tex`, Section 6.1, corrected
from the printed $\sin(10\pi x)\sin(10\pi x)$ typo on line 976). -/
noncomputable def manufacturedWave2D (x y t : ℝ) : ℝ :=
  Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * y) *
    (Real.cos (10 * Real.sqrt 2 * Real.pi * t) + Real.sin (10 * Real.sqrt 2 * Real.pi * t))

/-- Definitional unfolding of `manufacturedWave2D`. -/
theorem manufacturedWave2D_def :
    manufacturedWave2D = fun x y t : ℝ ↦
      Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * y) *
        (Real.cos (10 * Real.sqrt 2 * Real.pi * t) +
          Real.sin (10 * Real.sqrt 2 * Real.pi * t)) := by
  unfold manufacturedWave2D
  rfl

/-- Evaluation formula for `manufacturedWave2D`. -/
@[simp]
theorem manufacturedWave2D_apply (x y t : ℝ) :
    manufacturedWave2D x y t =
      Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * y) *
        (Real.cos (10 * Real.sqrt 2 * Real.pi * t) +
          Real.sin (10 * Real.sqrt 2 * Real.pi * t)) := by
  unfold manufacturedWave2D
  rfl

/-- Verification that `manufacturedWave2D` solves $\ddot{u} - \Delta u = 0$ identically. -/
theorem manufacturedWave2D_wave_eq (x y t : ℝ) :
    iteratedDeriv 2 (fun s ↦ manufacturedWave2D x y s) t -
      (iteratedDeriv 2 (fun ξ ↦ manufacturedWave2D ξ y t) x +
        iteratedDeriv 2 (fun η ↦ manufacturedWave2D x η t) y) = 0 := by
  let b : ℝ := 10 * Real.sqrt 2 * Real.pi
  have hx : iteratedDeriv 2 (fun ξ ↦ manufacturedWave2D ξ y t) x =
      -((10 * Real.pi) ^ 2) * manufacturedWave2D x y t := by
    have hfn : (fun ξ ↦ manufacturedWave2D ξ y t) =
        fun ξ ↦ Real.sin (10 * Real.pi * ξ) *
          (Real.sin (10 * Real.pi * y) * (Real.cos (b * t) + Real.sin (b * t))) := by
      ext ξ; simp only [manufacturedWave2D, b]; ring
    rw [hfn, iteratedDeriv_two_mul_const _ _ (differentiable_sin_mul _)
      (differentiable_deriv_sin_mul _), iteratedDeriv_two_sin_mul]
    simp only [manufacturedWave2D, b]; ring
  have hy : iteratedDeriv 2 (fun η ↦ manufacturedWave2D x η t) y =
      -((10 * Real.pi) ^ 2) * manufacturedWave2D x y t := by
    have hfn : (fun η ↦ manufacturedWave2D x η t) =
        fun η ↦ (Real.sin (10 * Real.pi * x) * (Real.cos (b * t) + Real.sin (b * t))) *
          Real.sin (10 * Real.pi * η) := by
      ext η; simp only [manufacturedWave2D, b]; ring
    rw [hfn, iteratedDeriv_two_const_mul _ _ (differentiable_sin_mul _)
      (differentiable_deriv_sin_mul _), iteratedDeriv_two_sin_mul]
    simp only [manufacturedWave2D, b]; ring
  have ht : iteratedDeriv 2 (fun s ↦ manufacturedWave2D x y s) t =
      -(b ^ 2) * manufacturedWave2D x y t :=
    iteratedDeriv_two_const_mul_cos_add_sin_mul
      (Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * y)) b t
  rw [ht, hx, hy]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfreq : b ^ 2 = 2 * (10 * Real.pi) ^ 2 := by
    calc b ^ 2 = 100 * Real.sqrt 2 ^ 2 * Real.pi ^ 2 := by simp only [b]; ring
      _ = 100 * 2 * Real.pi ^ 2 := by rw [hsq2]
      _ = 2 * (10 * Real.pi) ^ 2 := by ring
  rw [hfreq]
  ring

/-- Printed expression on line 976 of `Explicitrev4.tex` containing the typo $\sin(10\pi x)$ in
place of $\sin(10\pi y)$. -/
noncomputable def printedTypoWave2D (x _y t : ℝ) : ℝ :=
  Real.sin (10 * Real.pi * x) * Real.sin (10 * Real.pi * x) *
    (Real.cos (10 * Real.sqrt 2 * Real.pi * t) + Real.sin (10 * Real.sqrt 2 * Real.pi * t))

/-- **Source discrepancy counterexample witness**: the printed line-976 expression
`printedTypoWave2D` fails $\ddot{u} - \Delta u = 0$ on $(0, 1)^2$ (evaluated at
$(x, y, t) = (1/40, 1/20, 0)$, where $\ddot{u} - \Delta u = -100\pi^2 \ne 0$). -/
theorem printedTypoWave2D_not_wave_eq :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo (0 : ℝ) 1, ∃ t : ℝ,
      iteratedDeriv 2 (fun s ↦ printedTypoWave2D x y s) t -
        (iteratedDeriv 2 (fun ξ ↦ printedTypoWave2D ξ y t) x +
          iteratedDeriv 2 (fun η ↦ printedTypoWave2D x η t) y) ≠ 0 := by
  refine ⟨1 / 40, by norm_num, 1 / 20, by norm_num, 0, ?_⟩
  have hy0 : iteratedDeriv 2 (fun η ↦ printedTypoWave2D (1 / 40) η 0) (1 / 20) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hc : (fun η ↦ printedTypoWave2D (1 / 40) η 0) =
        fun _ ↦ printedTypoWave2D (1 / 40) 0 0 := rfl
    rw [hc]
    simp
  have hx0 : iteratedDeriv 2 (fun ξ ↦ printedTypoWave2D ξ (1 / 20) 0) (1 / 40) = 0 := by
    have hprod : ∀ ξ : ℝ, Real.sin (10 * Real.pi * ξ) * Real.sin (10 * Real.pi * ξ) =
        (1 - Real.cos (20 * Real.pi * ξ)) / 2 := fun ξ ↦ by
      have h2x : 20 * Real.pi * ξ = 2 * (10 * Real.pi * ξ) := by ring
      rw [h2x, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (10 * Real.pi * ξ)]
      ring
    have h0 : Real.cos (10 * Real.sqrt 2 * Real.pi * 0) +
        Real.sin (10 * Real.sqrt 2 * Real.pi * 0) = 1 := by simp
    have hfn : (fun ξ ↦ printedTypoWave2D ξ (1 / 20) 0) =
        fun ξ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (20 * Real.pi * ξ) := by
      ext ξ
      simp only [printedTypoWave2D, h0, mul_one, hprod]
      ring
    rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun ξ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (20 * Real.pi * ξ)) =
        fun ξ ↦ 10 * Real.pi * Real.sin (20 * Real.pi * ξ) := by
      ext ξ
      rw [deriv_fun_sub (differentiableAt_const _) ((differentiable_cos_mul _).const_mul _ _),
        deriv_const, deriv_const_mul _ (differentiable_cos_mul _ _), deriv_cos_mul]
      ring
    rw [hd1, deriv_const_mul _ (differentiable_sin_mul _ _), deriv_sin_mul]
    have hpi2 : 20 * Real.pi * (1 / 40 : ℝ) = Real.pi / 2 := by ring
    rw [hpi2, Real.cos_pi_div_two]
    ring
  have ht0 : iteratedDeriv 2 (fun s ↦ printedTypoWave2D (1 / 40) (1 / 20) s) 0 =
      -((10 * Real.sqrt 2 * Real.pi) ^ 2) * printedTypoWave2D (1 / 40) (1 / 20) 0 :=
    iteratedDeriv_two_const_mul_cos_add_sin_mul
      (Real.sin (10 * Real.pi * (1 / 40)) * Real.sin (10 * Real.pi * (1 / 40)))
      (10 * Real.sqrt 2 * Real.pi) 0
  rw [ht0, hx0, hy0, add_zero, sub_zero]
  have hval : printedTypoWave2D (1 / 40) (1 / 20) 0 = 1 / 2 := by
    simp only [printedTypoWave2D, mul_zero, Real.cos_zero, Real.sin_zero, add_zero, mul_one]
    have hpi4 : 10 * Real.pi * (1 / 40 : ℝ) = Real.pi / 4 := by ring
    rw [hpi4, Real.sin_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 4 := by ring
      _ = 2 / 4 := by rw [hsq2]
      _ = 1 / 2 := by norm_num
  rw [hval]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero
    (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) Real.pi_ne_zero)))
    (by norm_num)

/-- Manufactured 1D dispersion solution $u(x, t) = \sin(j \pi x) \cos(\pi t)$
(`Explicitrev4.tex`, Section 6.2, Eq. (55)). -/
noncomputable def manufacturedDispersion1D (j : ℕ) (x t : ℝ) : ℝ :=
  Real.sin ((j : ℝ) * Real.pi * x) * Real.cos (Real.pi * t)

/-- Definitional unfolding of `manufacturedDispersion1D`. -/
theorem manufacturedDispersion1D_def :
    manufacturedDispersion1D = fun (j : ℕ) (x t : ℝ) ↦
      Real.sin ((j : ℝ) * Real.pi * x) * Real.cos (Real.pi * t) := by
  unfold manufacturedDispersion1D
  rfl

/-- Evaluation formula for `manufacturedDispersion1D`. -/
@[simp]
theorem manufacturedDispersion1D_apply (j : ℕ) (x t : ℝ) :
    manufacturedDispersion1D j x t =
      Real.sin ((j : ℝ) * Real.pi * x) * Real.cos (Real.pi * t) := by
  unfold manufacturedDispersion1D
  rfl

/-- Verification that `manufacturedDispersion1D j` solves $\ddot{u} - \omega^2 u_{xx} = 0$ with
$\omega = 1 / j$ (`Explicitrev4.tex`, Section 6.2, line 996). -/
theorem manufacturedDispersion1D_wave_eq {j : ℕ} (hj : j ≠ 0) (x t : ℝ) :
    iteratedDeriv 2 (fun s ↦ manufacturedDispersion1D j x s) t -
      (1 / (j : ℝ)) ^ 2 * iteratedDeriv 2 (fun ξ ↦ manufacturedDispersion1D j ξ t) x = 0 := by
  have ht : iteratedDeriv 2 (fun s ↦ manufacturedDispersion1D j x s) t =
      -(Real.pi ^ 2) * manufacturedDispersion1D j x t := by
    change iteratedDeriv 2 (fun s ↦ Real.sin ((j : ℝ) * Real.pi * x) * Real.cos (Real.pi * s)) t = _
    rw [iteratedDeriv_two_const_mul _ _ (differentiable_cos_mul _) (differentiable_deriv_cos_mul _),
      iteratedDeriv_two_cos_mul]
    simp only [manufacturedDispersion1D]; ring
  have hx : iteratedDeriv 2 (fun ξ ↦ manufacturedDispersion1D j ξ t) x =
      -(((j : ℝ) * Real.pi) ^ 2) * manufacturedDispersion1D j x t := by
    change iteratedDeriv 2 (fun ξ ↦ Real.sin ((j : ℝ) * Real.pi * ξ) * Real.cos (Real.pi * t)) x = _
    rw [iteratedDeriv_two_mul_const _ _ (differentiable_sin_mul _) (differentiable_deriv_sin_mul _),
      iteratedDeriv_two_sin_mul]
    simp only [manufacturedDispersion1D]; ring
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  rw [ht, hx]
  field_simp [hj_ne]
  ring

/-- Manufactured 3D wave solution $u(x_1, x_2, x_3, t) = \sin(x_1)\sin(x_2)\sin(x_3)
(\cos(20\pi t) + \sin(20\pi t))$ (`Explicitrev4.tex`, Section 6.3, line 1010). -/
noncomputable def manufacturedWave3D (x₁ x₂ x₃ t : ℝ) : ℝ :=
  Real.sin x₁ * Real.sin x₂ * Real.sin x₃ *
    (Real.cos (20 * Real.pi * t) + Real.sin (20 * Real.pi * t))

/-- Definitional unfolding of `manufacturedWave3D`. -/
theorem manufacturedWave3D_def :
    manufacturedWave3D = fun x₁ x₂ x₃ t : ℝ ↦
      Real.sin x₁ * Real.sin x₂ * Real.sin x₃ *
        (Real.cos (20 * Real.pi * t) + Real.sin (20 * Real.pi * t)) := by
  unfold manufacturedWave3D
  rfl

/-- Evaluation formula for `manufacturedWave3D`. -/
@[simp]
theorem manufacturedWave3D_apply (x₁ x₂ x₃ t : ℝ) :
    manufacturedWave3D x₁ x₂ x₃ t =
      Real.sin x₁ * Real.sin x₂ * Real.sin x₃ *
        (Real.cos (20 * Real.pi * t) + Real.sin (20 * Real.pi * t)) := by
  unfold manufacturedWave3D
  rfl

/-- Verification that `manufacturedWave3D` solves $\ddot{u} - \omega^2 \Delta u = 0$ with wave
speed $\omega = 20\pi / \sqrt{3}$ (`Explicitrev4.tex`, Section 6.3, line 1010). -/
theorem manufacturedWave3D_wave_eq (x₁ x₂ x₃ t : ℝ) :
    iteratedDeriv 2 (fun s ↦ manufacturedWave3D x₁ x₂ x₃ s) t -
      (20 * Real.pi / Real.sqrt 3) ^ 2 *
        (iteratedDeriv 2 (fun ξ ↦ manufacturedWave3D ξ x₂ x₃ t) x₁ +
          iteratedDeriv 2 (fun η ↦ manufacturedWave3D x₁ η x₃ t) x₂ +
          iteratedDeriv 2 (fun ζ ↦ manufacturedWave3D x₁ x₂ ζ t) x₃) = 0 := by
  let b : ℝ := 20 * Real.pi
  have hx₁ : iteratedDeriv 2 (fun ξ ↦ manufacturedWave3D ξ x₂ x₃ t) x₁ =
      -manufacturedWave3D x₁ x₂ x₃ t := by
    have hfn : (fun ξ ↦ manufacturedWave3D ξ x₂ x₃ t) =
        fun ξ ↦ Real.sin (1 * ξ) * (Real.sin x₂ * Real.sin x₃ *
          (Real.cos (b * t) + Real.sin (b * t))) := by
      ext ξ; simp only [manufacturedWave3D, b, one_mul]; ring
    rw [hfn, iteratedDeriv_two_mul_const _ _ (differentiable_sin_mul 1)
      (differentiable_deriv_sin_mul 1), iteratedDeriv_two_sin_mul]
    simp only [manufacturedWave3D, b, one_mul]; ring
  have hx₂ : iteratedDeriv 2 (fun η ↦ manufacturedWave3D x₁ η x₃ t) x₂ =
      -manufacturedWave3D x₁ x₂ x₃ t := by
    have hfn : (fun η ↦ manufacturedWave3D x₁ η x₃ t) =
        fun η ↦ (Real.sin x₁ * Real.sin x₃ *
          (Real.cos (b * t) + Real.sin (b * t))) * Real.sin (1 * η) := by
      ext η; simp only [manufacturedWave3D, b, one_mul]; ring
    rw [hfn, iteratedDeriv_two_const_mul _ _ (differentiable_sin_mul 1)
      (differentiable_deriv_sin_mul 1), iteratedDeriv_two_sin_mul]
    simp only [manufacturedWave3D, b, one_mul]; ring
  have hx₃ : iteratedDeriv 2 (fun ζ ↦ manufacturedWave3D x₁ x₂ ζ t) x₃ =
      -manufacturedWave3D x₁ x₂ x₃ t := by
    have hfn : (fun ζ ↦ manufacturedWave3D x₁ x₂ ζ t) =
        fun ζ ↦ (Real.sin x₁ * Real.sin x₂ *
          (Real.cos (b * t) + Real.sin (b * t))) * Real.sin (1 * ζ) := by
      ext ζ; simp only [manufacturedWave3D, b, one_mul]; ring
    rw [hfn, iteratedDeriv_two_const_mul _ _ (differentiable_sin_mul 1)
      (differentiable_deriv_sin_mul 1), iteratedDeriv_two_sin_mul]
    simp only [manufacturedWave3D, b, one_mul]; ring
  have ht : iteratedDeriv 2 (fun s ↦ manufacturedWave3D x₁ x₂ x₃ s) t =
      -(b ^ 2) * manufacturedWave3D x₁ x₂ x₃ t :=
    iteratedDeriv_two_const_mul_cos_add_sin_mul
      (Real.sin x₁ * Real.sin x₂ * Real.sin x₃) b t
  rw [ht, hx₁, hx₂, hx₃, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Non-vacuity witness: a conforming 2-patch 1D piecewise-linear spline discretization on
$[0, 1] \cup [1, 2]$ (`numPatches = 2`, `localNumDof = ![2, 2]`, `globalNumDof = 3`) with
maximum patch multiplicity $N_{\mathrm{adj}} = 2$, continuous global basis functions
`S.globalBasis l`, and assembled additive Schwarz preconditioner satisfying
$\kappa(\mathbf{M}^{1/2} \boldsymbol{\mathcal{P}}_{\mathrm{ad}}^{-1} \mathbf{M}^{1/2}) \le
9 N_{\mathrm{adj}}^2 = 36$. -/
theorem exists_conformingMultiPatch_cond_witness :
    ∃ (G : MultiPatchGluing 2 ![2, 2] 3)
      (S : ConformingMultiPatchSpace 1 2 ![2, 2] 3)
      (M_loc M_cal : ∀ r : Fin 2, Matrix (Fin (![2, 2] r)) (Fin (![2, 2] r)) ℝ),
      S.gluingData = G ∧
      G.maxAdjPatches = 2 ∧
      (∀ l : Fin 3, ContinuousOn (S.globalBasis l) (⋃ r : Fin 2, S.patchClosure r)) ∧
      ∃ hSymm : (multiPatchSchwarzSymmMatrix G M_cal (multiPatchMassMatrix G M_loc)).PosDef,
        hSymm.spectralCond ≤
          ((3 / 2) / (1 / 2)) ^ 2 * (1 / 1) * 1 * (G.maxAdjPatches : ℝ) ^ 2 := by
  let G : MultiPatchGluing 2 ![2, 2] 3 :=
    { gluing := fun r i ↦
        ⟨r.1 + i.1, by
          have hi : i.1 < 2 := by fin_cases r <;> exact i.2
          omega⟩
      gluing_injective := fun r i j hij ↦ by
        have hv := congrArg Fin.val hij
        dsimp only at hv
        exact Fin.ext (by omega)
      gluing_surjective := fun l ↦ by
        fin_cases l
        · exact ⟨0, ⟨0, by simp⟩, rfl⟩
        · exact ⟨0, ⟨1, by simp⟩, rfl⟩
        · exact ⟨1, ⟨1, by simp⟩, rfl⟩ }
  have hmult0 : G.multiplicity 0 = 1 := by
    have hset : G.patchPairs 0 = {⟨0, ⟨0, by simp⟩⟩} := by
      ext ⟨r, i⟩
      fin_cases r <;> fin_cases i <;> decide
    simp [MultiPatchGluing.multiplicity_def, hset]
  have hmult1 : G.multiplicity 1 = 2 := by
    have hset : G.patchPairs 1 = {⟨0, ⟨1, by simp⟩⟩, ⟨1, ⟨0, by simp⟩⟩} := by
      ext ⟨r, i⟩
      fin_cases r <;> fin_cases i <;> decide
    rw [MultiPatchGluing.multiplicity_def, hset, Finset.card_pair (by decide)]
  have hmult2 : G.multiplicity 2 = 1 := by
    have hset : G.patchPairs 2 = {⟨1, ⟨1, by simp⟩⟩} := by
      ext ⟨r, i⟩
      fin_cases r <;> fin_cases i <;> decide
    simp [MultiPatchGluing.multiplicity_def, hset]
  have hmax : G.maxAdjPatches = 2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun l _ ↦ ?_
      fin_cases l <;> simp [hmult0, hmult1, hmult2]
    · exact le_of_eq_of_le hmult1.symm (G.multiplicity_le_maxAdjPatches 1)
  let patchCl : Fin 2 → Set (Fin 1 → ℝ) := fun r ↦
    Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (r.1 : ℝ) ((r.1 : ℝ) + 1)
  let locB : ∀ r : Fin 2, Fin (![2, 2] r) → (Fin 1 → ℝ) → ℝ := fun r i x ↦
    if x 0 ∈ Set.Icc (r.1 : ℝ) ((r.1 : ℝ) + 1) then
      if i.1 = 0 then ((r.1 : ℝ) + 1) - x 0 else x 0 - (r.1 : ℝ)
    else 0
  let S : ConformingMultiPatchSpace 1 2 ![2, 2] 3 :=
    { gluingData := G
      patchClosure := patchCl
      localBasis := locB
      support_subset := fun r i x hne k _ ↦ by
        fin_cases k
        by_contra hmem
        have h0 : locB r i x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hmem
        exact hne h0
      conformity := fun r s i j hgl x hx ↦ by
        have hx0 := hx.1 0 trivial
        have hx1 := hx.2 0 trivial
        have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by omega
        rcases h01 r with rfl | rfl <;> rcases h01 s with rfl | rfl <;>
          rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
          simp [G] at hgl <;>
          simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add,
            Nat.cast_one] at hx0 hx1 <;>
          simp only [locB, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
            Nat.cast_zero, zero_add, Nat.cast_one]
        · have hx_eq : x 0 = 1 := by linarith [hx0.2, hx1.1]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hx_eq]) h,
            ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hx_eq]) h, hx_eq]
          norm_num
        · have hx_eq : x 0 = 1 := by linarith [hx0.1, hx1.2]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hx_eq]) h,
            ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hx_eq]) h, hx_eq]
          norm_num }
  have hcont_S : ∀ l : Fin 3, ContinuousOn (S.globalBasis l) (⋃ r : Fin 2, S.patchClosure r) := by
    refine S.continuousOn_globalBasis
      (fun r ↦ isClosed_set_pi fun _ _ ↦ isClosed_Icc)
      (fun r i ↦ ?_)
      (fun r s j hno x hx ↦ ?_)
    · have heq : Set.EqOn (S.localBasis r i)
          (fun x : Fin 1 → ℝ ↦ if i.1 = 0 then ((r.1 : ℝ) + 1) - x 0 else x 0 - (r.1 : ℝ))
          (S.patchClosure r) := fun x hx ↦ by
        have hx0 : x 0 ∈ Set.Icc (r.1 : ℝ) ((r.1 : ℝ) + 1) := hx 0 trivial
        exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
      refine ContinuousOn.congr ?_ heq
      split_ifs
      · exact (continuous_const.sub (continuous_apply 0)).continuousOn
      · exact ((continuous_apply 0).sub continuous_const).continuousOn
    · have hx0 := hx.1 0 trivial
      have hx1 := hx.2 0 trivial
      have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by omega
      rcases h01 r with rfl | rfl <;> rcases h01 s with rfl | rfl <;> rcases h01 j with rfl | rfl
      · exact absurd rfl (hno ⟨0, by simp⟩)
      · exact absurd rfl (hno ⟨1, by simp⟩)
      · exact absurd (Fin.ext (by simp [S, G])) (hno ⟨1, by simp⟩)
      · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add,
          Nat.cast_one] at hx0 hx1
        have hx_eq : x 0 = 1 := by linarith [hx0.2, hx1.1]
        simp only [S, locB, Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_one]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num [hx_eq]) h, hx_eq]
        norm_num
      · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add,
          Nat.cast_one] at hx0 hx1
        have hx_eq : x 0 = 1 := by linarith [hx0.1, hx1.2]
        simp only [S, locB, Fin.val_zero, ↓reduceIte, Nat.cast_zero, zero_add]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num [hx_eq]) h, hx_eq]
        norm_num
      · exact absurd (Fin.ext (by simp [S, G])) (hno ⟨0, by simp⟩)
      · exact absurd rfl (hno ⟨0, by simp⟩)
      · exact absurd rfl (hno ⟨1, by simp⟩)
  let M_loc : ∀ r : Fin 2, Matrix (Fin (![2, 2] r)) (Fin (![2, 2] r)) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = j then (1 / 3 : ℝ) else 1 / 6
  have hdiag_val : ∀ (r : Fin 2) (i : Fin (![2, 2] r)), M_loc r i i = 1 / 3 := fun r i ↦ by
    simp [M_loc]
  have sum_fin2 : ∀ (n : ℕ) (hn : n = 2) (f : Fin n → ℝ),
      ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    rintro _ rfl f
    simp
  have hquad_loc : ∀ (r : Fin 2) (w : Fin (![2, 2] r) → ℝ),
      dotProduct w (M_loc r *ᵥ w) =
        (1 / 6 : ℝ) *
          (w ⟨0, by fin_cases r <;> simp⟩ ^ 2 +
            (w ⟨0, by fin_cases r <;> simp⟩ + w ⟨1, by fin_cases r <;> simp⟩) ^ 2 +
            w ⟨1, by fin_cases r <;> simp⟩ ^ 2) := by
    intro r w
    have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by omega
    rcases h01 r with rfl | rfl <;>
      (simp only [M_loc, dotProduct, Matrix.mulVec, Matrix.of_apply]
       rw [sum_fin2 _ (by simp), sum_fin2 _ (by simp), sum_fin2 _ (by simp)]
       simp only [Fin.mk.injEq, zero_ne_one, one_ne_zero, ↓reduceIte]
       ring)
  have hM_loc : ∀ r : Fin 2, (M_loc r).PosDef := by
    intro r
    have hsym : (M_loc r).IsSymm := by
      ext i j; simp [M_loc, eq_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hsym) fun w hw ↦ ?_
    rw [star_trivial, hquad_loc]
    have hne : w ⟨0, by fin_cases r <;> simp⟩ ≠ 0 ∨ w ⟨1, by fin_cases r <;> simp⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw
      ext i
      fin_cases r <;> fin_cases i
      · exact hall.1
      · exact hall.2
      · exact hall.1
      · exact hall.2
    rcases hne with h0 | h1
    · have hpos0 : 0 < w ⟨0, by fin_cases r <;> simp⟩ ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (w ⟨0, by fin_cases r <;> simp⟩ + w ⟨1, by fin_cases r <;> simp⟩),
        sq_nonneg (w ⟨1, by fin_cases r <;> simp⟩)]
    · have hpos1 : 0 < w ⟨1, by fin_cases r <;> simp⟩ ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (w ⟨0, by fin_cases r <;> simp⟩),
        sq_nonneg (w ⟨0, by fin_cases r <;> simp⟩ + w ⟨1, by fin_cases r <;> simp⟩)]
  have hriesz_loc : ∀ (r : Fin 2) (w : Fin (![2, 2] r) → ℝ),
      (1 / 2 : ℝ) * ∑ i, w i ^ 2 * M_loc r i i ≤ dotProduct w (M_loc r *ᵥ w) ∧
      dotProduct w (M_loc r *ᵥ w) ≤ (3 / 2 : ℝ) * ∑ i, w i ^ 2 * M_loc r i i := by
    intro r w
    rw [hquad_loc]
    have hdiag_sum : ∑ i, w i ^ 2 * M_loc r i i =
        (1 / 3 : ℝ) *
          (w ⟨0, by fin_cases r <;> simp⟩ ^ 2 + w ⟨1, by fin_cases r <;> simp⟩ ^ 2) := by
      have h01 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by omega
      rcases h01 r with rfl | rfl <;>
        (simp only [M_loc, Matrix.of_apply, ↓reduceIte]
         rw [sum_fin2 _ (by simp)]
         ring)
    rw [hdiag_sum]
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (w ⟨0, by fin_cases r <;> simp⟩ + w ⟨1, by fin_cases r <;> simp⟩)]
    · nlinarith [sq_nonneg (w ⟨0, by fin_cases r <;> simp⟩ - w ⟨1, by fin_cases r <;> simp⟩)]
  exact ⟨G, S, M_loc, M_loc, rfl, hmax, hcont_S,
    spectralCond_multiPatchSchwarzSymmMatrix_le G (by norm_num) (by norm_num) (by norm_num)
      hM_loc hM_loc
      (fun r w ↦ ⟨by linarith, by linarith⟩)
      hriesz_loc
      (fun r s i j _ ↦ by rw [hdiag_val, hdiag_val]; norm_num)⟩

end Papers.arxiv_2102_11536
