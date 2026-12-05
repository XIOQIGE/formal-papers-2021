module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.ProjectiveEndomorphism
public import Papers.arxiv_2110_09340.MainTheorems

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Induced Projective Endomorphism on $\mathbb{CP}^{k+m-2}$ and Conjecture 1 at Fixed Points

This module connects Sarah Koch's homogeneous polynomial map
$G_{k,m} \colon \mathbb{C}^{k+m-1} \to \mathbb{C}^{k+m-1}$ (for $k + m - 1 \ge 2$) to the
canonical projective endomorphism carrier `PaperLib.Dynamics.ProjectivePolyEndo (k + m - 2) d` on
$\mathbb{CP}^{k+m-2}$ (`TauCeti.ComplexProjectiveSpace (k + m - 2)`) under standard Lean axioms:

1. **`kochProjectiveEndo`**: the degree-$d$ holomorphic endomorphism of $\mathbb{CP}^{k+m-2}$
   induced by $G_{k,m}$, with affine lift conjugate to $G_{k,m}$ by the dimension-index equivalence.
2. **`isPostcriticallyAlgebraic_kochProjectiveEndo`**: $G_{k,m}$ induces a post-critically
   algebraic endomorphism of $\mathbb{CP}^{k+m-2}$ (Koch 2013; Section 1 & Proposition 3.6),
   whose post-critical hypersurface is the projective image of the hyperplane arrangement
   $\Delta_{k,m}$.
3. **`kochProjectiveEndo_fixedPt_eigenvalue`**: verifies Conjecture 1
   (`PaperLib.Dynamics.PostcriticallyAlgebraicPeriodicEigenvalueConjecture`) at every fixed point of
   `kochProjectiveEndo` on $\mathbb{CP}^{k+m-2}$ (every fixed-point eigenvalue $\mu$ satisfies
   $\mu = 0$ or $1 < \|\mu\|$).
4. **`kochProjectiveEndo_periodicOutside_eigenvalue`**: Theorem 1 on $\mathbb{CP}^{k+m-2}$ (every
   periodic-orbit eigenvalue outside the post-critical set satisfies $1 < \|\mu\|$).
-/

public section

namespace Papers.arxiv_2110_09340

open MvPolynomial Set Function TauCeti
open TauCeti.ComplexProjectiveSpace (projectivizationPiHomeomorph)
open scoped LinearAlgebra.Projectivization

section ProjectiveKoch

private def dimFinEquiv (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    Fin (k + (m : ℕ) - 2 + 1) ≃ Fin (k + (m : ℕ) - 1) :=
  finCongr (by omega)

private noncomputable def dimVecCLE (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    (Fin (k + (m : ℕ) - 2 + 1) → ℂ) ≃L[ℂ] (Fin (k + (m : ℕ) - 1) → ℂ) :=
  (LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) (dimFinEquiv k m hdim)).toContinuousLinearEquiv

private lemma dimVecCLE_apply (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) (r : Fin (k + (m : ℕ) - 1)) :
    dimVecCLE k m hdim v r = v ((dimFinEquiv k m hdim).symm r) := rfl

private lemma dimVecCLE_symm_apply (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) (r : Fin (k + (m : ℕ) - 2 + 1)) :
    (dimVecCLE k m hdim).symm x r = x (dimFinEquiv k m hdim r) := rfl

private noncomputable def coordPoly (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) (idx : ℕ) :
    MvPolynomial (Fin (k + (m : ℕ) - 2 + 1)) ℂ :=
  if h : 1 ≤ idx ∧ idx ≤ k + (m : ℕ) - 1 then
    MvPolynomial.X ⟨idx - 1, by omega⟩
  else 0

private lemma isHomogeneous_coordPoly (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) (idx : ℕ) :
    (coordPoly k m hdim idx).IsHomogeneous 1 := by
  unfold coordPoly
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℂ _
  · exact MvPolynomial.isHomogeneous_zero (Fin (k + (m : ℕ) - 2 + 1)) ℂ 1

private lemma eval_coordPoly (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) (idx : ℕ)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) :
    MvPolynomial.eval v (coordPoly k m hdim idx) = tupleAtZero (dimVecCLE k m hdim v) idx := by
  unfold coordPoly
  rw [tupleAtZero_def]
  split_ifs with h
  · rw [MvPolynomial.eval_X, dimVecCLE_apply]
    rfl
  · rw [map_zero]

private noncomputable def kochShiftPoly (β : ℂ) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    MvPolynomial (Fin (k + (m : ℕ) - 2 + 1)) ℂ :=
  if k = 0 then
    -coordPoly k m hdim ((m : ℕ) - 1)
  else
    MvPolynomial.C (-(β - 1)⁻¹) *
      (MvPolynomial.C β * coordPoly k m hdim (k + (m : ℕ) - 1) - coordPoly k m hdim (k - 1))

private lemma isHomogeneous_kochShiftPoly (β : ℂ) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    (kochShiftPoly β k m hdim).IsHomogeneous 1 := by
  unfold kochShiftPoly
  split_ifs with hk
  · exact (isHomogeneous_coordPoly k m hdim _).neg
  · have h1 :=
      (MvPolynomial.isHomogeneous_C _ β).mul (isHomogeneous_coordPoly k m hdim (k + (m : ℕ) - 1))
    rw [zero_add] at h1
    have h2 := h1.sub (isHomogeneous_coordPoly k m hdim (k - 1))
    have h3 := (MvPolynomial.isHomogeneous_C _ (-(β - 1)⁻¹)).mul h2
    rwa [zero_add] at h3

private lemma eval_kochShiftPoly (β : ℂ) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) :
    MvPolynomial.eval v (kochShiftPoly β k m hdim) =
      kochShiftTerm β k m (dimVecCLE k m hdim v) := by
  unfold kochShiftPoly
  rw [kochShiftTerm_def]
  split_ifs with hk
  · rw [map_neg, eval_coordPoly]
  · simp only [map_mul, map_sub, MvPolynomial.eval_C, eval_coordPoly]
    ring

private noncomputable def kochCoordPoly (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (hdim : 2 ≤ k + (m : ℕ) - 1) (r : Fin (k + (m : ℕ) - 2 + 1)) :
    MvPolynomial (Fin (k + (m : ℕ) - 2 + 1)) ℂ :=
  if k = 0 then
    coordPoly k m hdim r.1 ^ d - coordPoly k m hdim ((m : ℕ) - 1) ^ d
  else
    (coordPoly k m hdim r.1 + kochShiftPoly β k m hdim) ^ d

private lemma isHomogeneous_kochCoordPoly (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (hdim : 2 ≤ k + (m : ℕ) - 1) (r : Fin (k + (m : ℕ) - 2 + 1)) :
    (kochCoordPoly d β k m hdim r).IsHomogeneous d := by
  unfold kochCoordPoly
  split_ifs with hk
  · have h1 := (isHomogeneous_coordPoly k m hdim r.1).pow d
    have h2 := (isHomogeneous_coordPoly k m hdim ((m : ℕ) - 1)).pow d
    simpa only [one_mul] using h1.sub h2
  · have h1 := (isHomogeneous_coordPoly k m hdim r.1).add (isHomogeneous_kochShiftPoly β k m hdim)
    simpa only [one_mul] using h1.pow d

private lemma eval_kochCoordPoly {d : ℕ} (hd : 1 ≤ d) (β : ℂ) (k : ℕ) (m : ℕ+)
    (hdim : 2 ≤ k + (m : ℕ) - 1) (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ)
    (r : Fin (k + (m : ℕ) - 2 + 1)) :
    MvPolynomial.eval v (kochCoordPoly d β k m hdim r) =
      kochMapG d β k m (dimVecCLE k m hdim v) (dimFinEquiv k m hdim r) := by
  unfold kochCoordPoly
  rw [kochMapG_apply_eq_tupleAtZero hd]
  have hr_val : (dimFinEquiv k m hdim r).1 = r.1 := rfl
  split_ifs with hk
  · simp only [map_sub, map_pow, eval_coordPoly, hr_val]
  · simp only [map_pow, map_add, eval_coordPoly, eval_kochShiftPoly, hr_val]

/-- The degree-$d$ holomorphic endomorphism of $\mathbb{CP}^{k+m-2}$ induced by Sarah Koch's
homogeneous map $G_{k,m} \colon \mathbb{C}^{k+m-1} \to \mathbb{C}^{k+m-1}$ when
$k + m - 1 \ge 2$. -/
noncomputable def kochProjectiveEndo (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    PaperLib.Dynamics.ProjectivePolyEndo (k + (m : ℕ) - 2) d where
  poly := kochCoordPoly d β k m hdim
  isHomogeneous := isHomogeneous_kochCoordPoly d β k m hdim
  eq_zero_iff v := by
    have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
    let Φ := kochConjEquiv β hβ0 hβ1 k m
    constructor
    · intro h0
      have hG0 : kochMapG d β k m (dimVecCLE k m hdim v) = 0 := by
        ext r
        have hr := h0 ((dimFinEquiv k m hdim).symm r)
        rw [eval_kochCoordPoly (by omega), Equiv.apply_symm_apply] at hr
        exact hr
      have hF0 : moduliMap d β hd hβd hβ1 k m (Φ (dimVecCLE k m hdim v)) = 0 := by
        rw [← semiconj_kochConjEquiv d β hd hβd hβ1 k m, hG0, map_zero]
      have hΦ0 : Φ (dimVecCLE k m hdim v) = 0 :=
        (moduliMap_eq_zero_iff d β hd hβd hβ1 k m _).mp hF0
      exact (dimVecCLE k m hdim).injective
        (Φ.injective (hΦ0.trans (map_zero Φ).symm) |>.trans (map_zero _).symm)
    · rintro rfl r
      rw [eval_kochCoordPoly (by omega), map_zero]
      have hΦ0 : Φ (kochMapG d β k m 0) = 0 := by
        rw [semiconj_kochConjEquiv d β hd hβd hβ1 k m, map_zero,
          (moduliMap_eq_zero_iff d β hd hβd hβ1 k m 0).mpr rfl]
      exact congrFun (Φ.injective (hΦ0.trans (map_zero Φ).symm)) (dimFinEquiv k m hdim r)

/-- Pointwise evaluation of the affine lift of `kochProjectiveEndo` agrees with `kochMapG`. -/
theorem kochProjectiveEndo_affineLift_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) (r : Fin (k + (m : ℕ) - 2 + 1)) :
    (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift v r =
      kochMapG d β k m (fun i ↦ v ⟨i.1, by omega⟩) ⟨r.1, by omega⟩ := by
  rw [PaperLib.Dynamics.ProjectivePolyEndo.affineLift_apply]
  exact eval_kochCoordPoly (by omega) β k m hdim v r

private lemma kochProjectiveEndo_affineLift_eq (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) :
    (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift v =
      (dimVecCLE k m hdim).symm (kochMapG d β k m (dimVecCLE k m hdim v)) := by
  ext r
  rw [PaperLib.Dynamics.ProjectivePolyEndo.affineLift_apply, dimVecCLE_symm_apply]
  exact eval_kochCoordPoly (by omega) β k m hdim v r

private lemma semiconj_dimVecCLE_affineLift (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    Function.Semiconj (dimVecCLE k m hdim)
      (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift
      (kochMapG d β k m) := by
  intro v
  rw [kochProjectiveEndo_affineLift_eq, ContinuousLinearEquiv.apply_symm_apply]

private lemma dimVecCLE_mem_postCriticalSet_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) :
    dimVecCLE k m hdim v ∈ postCriticalSet (kochMapG d β k m) ↔
      v ∈ ⋃ j ≥ 1,
        (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift^[j] ''
          {w | ¬ Function.Bijective
            (fderiv ℂ (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift w)} := by
  let F := kochProjectiveEndo d β hd hβd hβ1 k m hdim
  let ψ := dimVecCLE k m hdim
  have hsemi : Function.Semiconj ψ F.affineLift (kochMapG d β k m) :=
    semiconj_dimVecCLE_affineLift d β hd hβd hβ1 k m hdim
  have hcrit_iff : ∀ w : Fin (k + (m : ℕ) - 2 + 1) → ℂ,
      ψ w ∈ criticalSet (kochMapG d β k m) ↔ ¬ Function.Bijective (fderiv ℂ F.affineLift w) := by
    intro w
    rw [mem_criticalSet_iff]
    have hcomp : fderiv ℂ (kochMapG d β k m) (ψ w) ∘L ψ.toContinuousLinearMap =
        ψ.toContinuousLinearMap ∘L fderiv ℂ F.affineLift w := by
      have h1 : HasFDerivAt (kochMapG d β k m ∘ ψ)
          ((fderiv ℂ (kochMapG d β k m) (ψ w)).comp ψ.toContinuousLinearMap) w :=
        (differentiable_kochMapG d β k m (ψ w)).hasFDerivAt.comp w ψ.hasFDerivAt
      have h2 : HasFDerivAt (ψ ∘ F.affineLift)
          (ψ.toContinuousLinearMap.comp (fderiv ℂ F.affineLift w)) w :=
        ψ.hasFDerivAt.comp w (F.differentiable_affineLift w).hasFDerivAt
      have heq : kochMapG d β k m ∘ ψ = ψ ∘ F.affineLift := hsemi.comp_eq.symm
      exact h1.unique (heq ▸ h2)
    have hfn : (fderiv ℂ (kochMapG d β k m) (ψ w)) ∘ (ψ : _ → _) =
        (ψ : _ → _) ∘ (fderiv ℂ F.affineLift w) :=
      funext fun u ↦ ContinuousLinearMap.ext_iff.mp hcomp u
    have hbij : Function.Bijective (fderiv ℂ (kochMapG d β k m) (ψ w)) ↔
        Function.Bijective (fderiv ℂ F.affineLift w) := by
      constructor
      · intro h
        have hcomp_bij : Function.Bijective ((ψ : _ → _) ∘ fderiv ℂ F.affineLift w) := by
          rw [← hfn]; exact h.comp ψ.bijective
        exact ⟨fun a b hab ↦ hcomp_bij.1 (by simp [hab]),
          fun y ↦ by
            obtain ⟨x, hx⟩ := hcomp_bij.2 (ψ y)
            exact ⟨x, ψ.injective hx⟩⟩
      · intro h
        have hcomp_bij : Function.Bijective (fderiv ℂ (kochMapG d β k m) (ψ w) ∘ (ψ : _ → _)) := by
          rw [hfn]; exact ψ.bijective.comp h
        exact ⟨fun a b hab ↦ by
            have := hcomp_bij.1 (show fderiv ℂ (kochMapG d β k m) (ψ w) (ψ (ψ.symm a)) =
              fderiv ℂ (kochMapG d β k m) (ψ w) (ψ (ψ.symm b)) by simpa using hab)
            simpa using congrArg ψ this,
          fun y ↦ by
            obtain ⟨x, hx⟩ := hcomp_bij.2 y
            exact ⟨ψ x, hx⟩⟩
    exact not_congr hbij
  rw [mem_postCriticalSet_iff]
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, hj, x, hx_crit, hxj⟩
    refine ⟨j, hj, ψ.symm x, (hcrit_iff (ψ.symm x)).mp (by simpa using hx_crit), ?_⟩
    apply ψ.injective
    rw [hsemi.iterate_right j, ContinuousLinearEquiv.apply_symm_apply, hxj]
  · rintro ⟨j, hj, w, hw_crit, hwv⟩
    refine ⟨j, hj, ψ w, (hcrit_iff w).mpr hw_crit, ?_⟩
    rw [← hsemi.iterate_right j, hwv]

/-! ### Post-critical algebraicity of `kochProjectiveEndo` -/

private noncomputable def phiCoordPoly (β : ℂ) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (i : Fin (k + (m : ℕ))) : MvPolynomial (Fin (k + (m : ℕ) - 2 + 1)) ℂ :=
  if i.1 < k + (m : ℕ) - 1 then
    if k = 0 then coordPoly k m hdim (i.1 + 1)
    else coordPoly k m hdim i.1 + kochShiftPoly β k m hdim
  else
    if k = 0 then 0
    else MvPolynomial.C β⁻¹ * (coordPoly k m hdim (k - 1) + kochShiftPoly β k m hdim)

private lemma isHomogeneous_phiCoordPoly (β : ℂ) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (i : Fin (k + (m : ℕ))) : (phiCoordPoly β k m hdim i).IsHomogeneous 1 := by
  unfold phiCoordPoly
  split_ifs with h hk hk
  · exact isHomogeneous_coordPoly k m hdim _
  · exact (isHomogeneous_coordPoly k m hdim _).add (isHomogeneous_kochShiftPoly β k m hdim)
  · exact MvPolynomial.isHomogeneous_zero (Fin (k + (m : ℕ) - 2 + 1)) ℂ 1
  · have h1 :=
      (isHomogeneous_coordPoly k m hdim (k - 1)).add (isHomogeneous_kochShiftPoly β k m hdim)
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ β⁻¹).mul h1

private lemma eval_phiCoordPoly {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+)
    (hdim : 2 ≤ k + (m : ℕ) - 1) (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ)
    (i : Fin (k + (m : ℕ))) :
    MvPolynomial.eval v (phiCoordPoly β k m hdim i) =
      (kochConjEquiv β hβ0 hβ1 k m (dimVecCLE k m hdim v) : ℕ+ → ℂ)
        ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by
  let x := dimVecCLE k m hdim v
  let Y := kochConjEquiv β hβ0 hβ1 k m x
  have hcoord : ∀ {idx : ℕ}, idx ≤ k + (m : ℕ) - 1 →
      seqAtZero (Y : ℕ+ → ℂ) idx = tupleAtZero (tauEquiv β hβ0 hβ1 k m x) idx := by
    intro idx hidx
    have hY : moduliCoordEquiv β hβ0 k m Y = tauEquiv β hβ0 hβ1 k m x := by
      ext r
      simpa [Y] using congrFun (moduliCoordCLE_kochConjEquiv β hβ0 hβ1 k m x) r
    rw [← tupleAtZero_moduliCoordEquiv β hβ0 k m Y hidx, hY]
  unfold phiCoordPoly
  split_ifs with hi hk hk
  · subst hk
    have h1 := hcoord (idx := i.1 + 1) (by omega)
    rw [seqAtZero_of_pos _ (Nat.succ_pos i.1),
      tupleAtZero_of_bounds _ (by omega) (by omega), tauEquiv_apply] at h1
    simp only [↓reduceIte] at h1
    rw [eval_coordPoly, tupleAtZero_of_bounds x (by omega) (by omega)]
    exact h1.symm
  · have h1 := hcoord (idx := i.1 + 1) (by omega)
    rw [seqAtZero_of_pos _ (Nat.succ_pos i.1),
      tupleAtZero_of_bounds _ (by omega) (by omega), tauEquiv_apply] at h1
    simp only [hk, ↓reduceIte] at h1
    rw [map_add, eval_coordPoly, eval_kochShiftPoly]
    exact h1.symm
  · subst hk
    have hi_eq : i.1 + 1 = (m : ℕ) := by have := i.2; omega
    have hH := mem_hyperSubspace_zero_iff hβ0 |>.mp (mem_moduliSubspace_iff.mp Y.2).2
    rw [map_zero, show (⟨i.1 + 1, Nat.succ_pos i.1⟩ : ℕ+) = m from PNat.eq hi_eq, hH]
  · have hi_eq : i.1 + 1 = k + (m : ℕ) := by have := i.2; omega
    have hH := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp Y.2).2)
    have hkm : (Y : ℕ+ → ℂ) ⟨i.1 + 1, Nat.succ_pos i.1⟩ =
        β⁻¹ * seqAtZero (Y : ℕ+ → ℂ) k := by
      have hLHS : seqAtZero (Y : ℕ+ → ℂ) (k + (m : ℕ)) =
          (Y : ℕ+ → ℂ) ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by
        rw [seqAtZero_of_pos _ (by omega)]
        exact congrArg (Y : ℕ+ → ℂ) (PNat.eq hi_eq.symm)
      rw [hLHS] at hH
      apply mul_left_cancel₀ hβ0
      rw [← mul_assoc, mul_inv_cancel₀ hβ0, one_mul, hH]
    rw [hkm, hcoord (idx := k) (by have := m.pos; omega),
      tupleAtZero_of_bounds _ (by omega) (by have := m.pos; omega), tauEquiv_apply]
    simp only [hk, ↓reduceIte, map_mul, map_add, MvPolynomial.eval_C, eval_coordPoly,
      eval_kochShiftPoly]
    rfl

private def strictPairs (k : ℕ) (m : ℕ+) : Finset (Fin (k + (m : ℕ)) × Fin (k + (m : ℕ))) :=
  (Finset.univ.product Finset.univ).filter fun p ↦ p.1 < p.2

private noncomputable def deltaHypersurfacePoly (β : ℂ) (k : ℕ) (m : ℕ+)
    (hdim : 2 ≤ k + (m : ℕ) - 1) : MvPolynomial (Fin (k + (m : ℕ) - 2 + 1)) ℂ :=
  ∏ p ∈ strictPairs k m, (phiCoordPoly β k m hdim p.1 - phiCoordPoly β k m hdim p.2)

private lemma isHomogeneous_deltaHypersurfacePoly (β : ℂ) (k : ℕ) (m : ℕ+)
    (hdim : 2 ≤ k + (m : ℕ) - 1) :
    (deltaHypersurfacePoly β k m hdim).IsHomogeneous (strictPairs k m).card := by
  unfold deltaHypersurfacePoly
  have h := MvPolynomial.IsHomogeneous.prod (strictPairs k m)
    (fun p ↦ phiCoordPoly β k m hdim p.1 - phiCoordPoly β k m hdim p.2) (fun _ ↦ 1)
    fun p _ ↦ (isHomogeneous_phiCoordPoly β k m hdim p.1).sub
      (isHomogeneous_phiCoordPoly β k m hdim p.2)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

private lemma deltaHypersurfacePoly_ne_zero {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    deltaHypersurfacePoly β k m hdim ≠ 0 := by
  unfold deltaHypersurfacePoly
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp_lt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
  have hp2_lt : p.2.1 < k + (m : ℕ) := p.2.2
  have hp1_lt : p.1.1 < k + (m : ℕ) - 1 := by omega
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  let e := moduliCoordEquiv β hβ0 k m
  let e1 : Fin (k + (m : ℕ) - 1) → ℂ := Pi.single (M := fun _ ↦ ℂ) ⟨p.1.1, hp1_lt⟩ (1 : ℂ)
  let w : ↥(moduliSubspace β k m) := e.symm e1
  let v : Fin (k + (m : ℕ) - 2 + 1) → ℂ := (dimVecCLE k m hdim).symm (Φ.symm w)
  have hw_eval : ∀ r : Fin (k + (m : ℕ) - 1),
      (w : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩ = e1 r := by
    intro r
    have h1 := congrFun (e.apply_symm_apply e1) r
    simpa [e, w, moduliCoordEquiv_apply] using h1
  have hdiff_ne : (w : ℕ+ → ℂ) ⟨p.1.1 + 1, Nat.succ_pos _⟩ ≠
      (w : ℕ+ → ℂ) ⟨p.2.1 + 1, Nat.succ_pos _⟩ := by
    have hp1_val : (w : ℕ+ → ℂ) ⟨p.1.1 + 1, Nat.succ_pos _⟩ = 1 := by
      simpa [e1] using hw_eval ⟨p.1.1, hp1_lt⟩
    by_cases hp2_small : p.2.1 < k + (m : ℕ) - 1
    · have hp2_val : (w : ℕ+ → ℂ) ⟨p.2.1 + 1, Nat.succ_pos _⟩ = 0 := by
        rw [hw_eval ⟨p.2.1, hp2_small⟩]
        have hne : (⟨p.2.1, hp2_small⟩ : Fin (k + (m : ℕ) - 1)) ≠ ⟨p.1.1, hp1_lt⟩ :=
          fun h ↦ by have := Fin.mk.inj h; omega
        exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hne (1 : ℂ)
      rw [hp1_val, hp2_val]
      exact one_ne_zero
    · have hp2_eq : p.2.1 + 1 = k + (m : ℕ) := by omega
      have hH := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp w.2).2)
      have hkm_eq : β * (w : ℕ+ → ℂ) ⟨p.2.1 + 1, Nat.succ_pos _⟩ = seqAtZero (w : ℕ+ → ℂ) k := by
        rwa [seqAtZero_of_pos _ (by omega),
          show (⟨k + (m : ℕ), by omega⟩ : ℕ+) = ⟨p.2.1 + 1, Nat.succ_pos _⟩ from
            PNat.eq hp2_eq.symm] at hH
      rw [hp1_val]
      intro h1
      rw [← h1, mul_one] at hkm_eq
      by_cases hk0 : k = 0
      · subst hk0
        rw [seqAtZero_zero] at hkm_eq
        exact hβ0 hkm_eq
      · have hk_lt : k - 1 < k + (m : ℕ) - 1 := by have := m.pos; omega
        have hk_pnat : (⟨k, by omega⟩ : ℕ+) = ⟨(k - 1) + 1, Nat.succ_pos _⟩ :=
          PNat.eq (by change k = k - 1 + 1; omega)
        rw [seqAtZero_of_pos _ (by omega), hk_pnat, hw_eval ⟨k - 1, hk_lt⟩] at hkm_eq
        by_cases hp1k : p.1.1 = k - 1
        · have hfin : (⟨k - 1, hk_lt⟩ : Fin (k + (m : ℕ) - 1)) = ⟨p.1.1, hp1_lt⟩ :=
            Fin.ext hp1k.symm
          rw [hfin] at hkm_eq
          simp only [e1, Pi.single_eq_same] at hkm_eq
          exact hβ1 hkm_eq
        · have hne : (⟨k - 1, hk_lt⟩ : Fin (k + (m : ℕ) - 1)) ≠ ⟨p.1.1, hp1_lt⟩ :=
            fun h ↦ hp1k (congrArg Fin.val h).symm
          have he1_zero : e1 ⟨k - 1, hk_lt⟩ = 0 :=
            Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hne (1 : ℂ)
          rw [he1_zero] at hkm_eq
          exact hβ0 hkm_eq
  intro hzero
  have hev :
      MvPolynomial.eval v (phiCoordPoly β k m hdim p.1 - phiCoordPoly β k m hdim p.2) = 0 := by
    rw [hzero, map_zero]
  rw [map_sub, eval_phiCoordPoly hβ0 hβ1, eval_phiCoordPoly hβ0 hβ1] at hev
  have hΦv : kochConjEquiv β hβ0 hβ1 k m (dimVecCLE k m hdim v) = w := by
    simp [v, Φ]
  rw [hΦv] at hev
  exact hdiff_ne (sub_eq_zero.mp hev)

private lemma eval_deltaHypersurfacePoly_eq_zero_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    (v : Fin (k + (m : ℕ) - 2 + 1) → ℂ) :
    MvPolynomial.eval v (deltaHypersurfacePoly β k m hdim) = 0 ↔
      v ∈ ⋃ j ≥ 1,
        (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift^[j] ''
          {w | ¬ Function.Bijective
            (fderiv ℂ (kochProjectiveEndo d β hd hβd hβ1 k m hdim).affineLift w)} := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  rw [← dimVecCLE_mem_postCriticalSet_iff d β hd hβd hβ1 k m hdim v]
  have hΦ_pc : dimVecCLE k m hdim v ∈ postCriticalSet (kochMapG d β k m) ↔
      kochConjEquiv β hβ0 hβ1 k m (dimVecCLE k m hdim v) ∈ deltaSet β k m := by
    rw [← postCriticalSet_moduliMap_eq_deltaSet d β hd hβd hβ1 k m,
      ← image_kochConjEquiv_postCriticalSet d β hd hβd hβ1 k m]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩,
      fun ⟨x, hx, hxe⟩ ↦ (kochConjEquiv β hβ0 hβ1 k m).injective hxe ▸ hx⟩
  rw [hΦ_pc, mem_deltaSet_iff]
  simp only [deltaHypersurfacePoly, map_prod, Finset.prod_eq_zero_iff, map_sub,
    eval_phiCoordPoly hβ0 hβ1, sub_eq_zero]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    have hlt : a.1 < b.1 := (Finset.mem_filter.mp hab).2
    exact ⟨⟨a.1 + 1, Nat.succ_pos _⟩, ⟨b.1 + 1, Nat.succ_pos _⟩,
      by exact_mod_cast Nat.succ_lt_succ hlt, by change b.1 + 1 ≤ k + (m : ℕ); exact b.2, heq⟩
  · rintro ⟨i, j, hij, hj_le, heq⟩
    have hi_pos : 0 < (i : ℕ) := i.pos
    have hj_pos : 0 < (j : ℕ) := j.pos
    let a : Fin (k + (m : ℕ)) := ⟨(i : ℕ) - 1, by have : (i : ℕ) < (j : ℕ) := hij; omega⟩
    let b : Fin (k + (m : ℕ)) := ⟨(j : ℕ) - 1, by omega⟩
    refine ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        by change (i : ℕ) - 1 < (j : ℕ) - 1; have : (i : ℕ) < (j : ℕ) := hij; omega⟩, ?_⟩
    have ha : (⟨a.1 + 1, Nat.succ_pos _⟩ : ℕ+) = i :=
      PNat.eq (by change (i : ℕ) - 1 + 1 = (i : ℕ); omega)
    have hb : (⟨b.1 + 1, Nat.succ_pos _⟩ : ℕ+) = j :=
      PNat.eq (by change (j : ℕ) - 1 + 1 = (j : ℕ); omega)
    rw [ha, hb]
    exact heq

/-- Sarah Koch's induced projective endomorphism `kochProjectiveEndo` on $\mathbb{CP}^{k+m-2}$
is post-critically algebraic (Section 1 & Proposition 3.6). -/
theorem isPostcriticallyAlgebraic_kochProjectiveEndo (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1) :
    (kochProjectiveEndo d β hd hβd hβ1 k m hdim).IsPostcriticallyAlgebraic := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let F := kochProjectiveEndo d β hd hβd hβ1 k m hdim
  let H := deltaHypersurfacePoly β k m hdim
  have hdeg : 1 ≤ (strictPairs k m).card := by
    refine Finset.one_le_card.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Nat.zero_lt_one⟩
  rw [PaperLib.Dynamics.ProjectivePolyEndo.isPostcriticallyAlgebraic_iff,
    PaperLib.Dynamics.isProjectiveHypersurface_iff]
  refine ⟨(strictPairs k m).card, H, hdeg, deltaHypersurfacePoly_ne_zero hβ0 hβ1 k m hdim,
    isHomogeneous_deltaHypersurfacePoly β k m hdim, ?_⟩
  ext q
  refine Projectivization.ind (fun v hv ↦ ?_) q
  rw [(isHomogeneous_deltaHypersurfacePoly β k m hdim).mem_projectiveZeroSet_mk_iff hv,
    show MvPolynomial.aeval v H = MvPolynomial.eval v H from rfl,
    eval_deltaHypersurfacePoly_eq_zero_iff d β hd hβd hβ1 k m hdim v]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨p, hp_pc, hp_eq⟩
    exact F.mem_postCriticalSet_iff_affineLift.mp hp_pc v hv hp_eq
  · intro hv_pc
    refine ⟨(projectivizationPiHomeomorph (k + (m : ℕ) - 2)).symm (Projectivization.mk ℂ v hv), ?_,
      (projectivizationPiHomeomorph (k + (m : ℕ) - 2)).apply_symm_apply _⟩
    rw [F.mem_postCriticalSet_iff_affineLift]
    intro v' hv' hp'
    have hmk : Projectivization.mk ℂ v hv = Projectivization.mk ℂ v' hv' := by
      rw [← hp', (projectivizationPiHomeomorph (k + (m : ℕ) - 2)).apply_symm_apply]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ v v' hv hv').mp hmk
    have hev0 : MvPolynomial.eval v H = 0 :=
      (eval_deltaHypersurfacePoly_eq_zero_iff d β hd hβd hβ1 k m hdim v).mpr hv_pc
    have hev' : MvPolynomial.eval v' H = 0 := by
      have hsc := (isHomogeneous_deltaHypersurfacePoly β k m hdim).eval_smul (c : ℂ) v'
      have hv_eq : (c : ℂ) • v' = v := by simpa [Units.smul_def] using hc
      rw [hv_eq, hev0] at hsc
      exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero _ c.ne_zero)
    exact (eval_deltaHypersurfacePoly_eq_zero_iff d β hd hβd hβ1 k m hdim v').mp hev'

/-! ### Verification of Conjecture 1 at fixed points and Theorem 1 on $\mathbb{CP}^{k+m-2}$ -/

private lemma differentiable_iterate_kochMapG (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) (n : ℕ) :
    Differentiable ℂ ((kochMapG d β k m)^[n]) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih =>
    rw [show (kochMapG d β k m)^[n + 1] = kochMapG d β k m ∘ (kochMapG d β k m)^[n] from
      funext fun x ↦ iterate_succ_apply' _ n x]
    exact (differentiable_kochMapG d β k m).comp ih

/-- **Conjecture 1 for Koch maps at fixed points** (Section 1, Theorem A on $\mathbb{CP}^{k+m-2}$):
every fixed-point eigenvalue $\mu$ of `kochProjectiveEndo` on $\mathbb{CP}^{k+m-2}$ satisfies
$\mu = 0$ or $1 < \|\mu\|$. -/
theorem kochProjectiveEndo_fixedPt_eigenvalue (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    {p : ComplexProjectiveSpace (k + (m : ℕ) - 2)} {μ : ℂ}
    (hμ : (kochProjectiveEndo d β hd hβd hβ1 k m hdim).HasPeriodicEigenvalue 1 p μ) :
    μ = 0 ∨ 1 < ‖μ‖ := by
  let F := kochProjectiveEndo d β hd hβd hβ1 k m hdim
  let ψ := dimVecCLE k m hdim
  obtain ⟨v, _, _, hFv, heig⟩ := F.exists_iterate_fixed_hasEigenvalue hd hμ
  rw [Function.iterate_one] at hFv heig
  have hsemi := semiconj_dimVecCLE_affineLift d β hd hβd hβ1 k m hdim
  have hfix : IsFixedPt (kochMapG d β k m) (ψ v) := by
    change kochMapG d β k m (ψ v) = ψ v
    rw [← hsemi v, hFv]
  have hcomp : fderiv ℂ (kochMapG d β k m) (ψ v) ∘L ψ.toContinuousLinearMap =
      ψ.toContinuousLinearMap ∘L fderiv ℂ F.affineLift v := by
    have h1 : HasFDerivAt (kochMapG d β k m ∘ ψ)
        ((fderiv ℂ (kochMapG d β k m) (ψ v)).comp ψ.toContinuousLinearMap) v :=
      (differentiable_kochMapG d β k m (ψ v)).hasFDerivAt.comp v ψ.hasFDerivAt
    have h2 : HasFDerivAt (ψ ∘ F.affineLift)
        (ψ.toContinuousLinearMap.comp (fderiv ℂ F.affineLift v)) v :=
      ψ.hasFDerivAt.comp v (F.differentiable_affineLift v).hasFDerivAt
    exact h1.unique (hsemi.comp_eq.symm ▸ h2)
  rcases heig.exists_hasEigenvector with ⟨u, hu_mem, hu0⟩
  rw [Module.End.mem_eigenspace_iff] at hu_mem
  have hG_eig : HasFixedPtEigenvalue (kochMapG d β k m) (ψ v) μ := by
    refine hasFixedPtEigenvalue_iff.mpr ⟨hfix,
      Module.End.hasEigenvalue_of_hasEigenvector (x := ψ u) ⟨?_, fun h0 ↦
        hu0 (ψ.injective (h0.trans (map_zero ψ).symm))⟩⟩
    rw [Module.End.mem_eigenspace_iff]
    change fderiv ℂ (kochMapG d β k m) (ψ v) (ψ u) = μ • ψ u
    have h := ContinuousLinearMap.ext_iff.mp hcomp u
    change fderiv ℂ (kochMapG d β k m) (ψ v) (ψ u) = ψ (fderiv ℂ F.affineLift v u) at h
    rw [h, show fderiv ℂ F.affineLift v u = μ • u from hu_mem, map_smul]
  exact theoremA d β hd hβd hβ1 k m hG_eig

/-- **Theorem 1 on $\mathbb{CP}^{k+m-2}$** (`\label{thm:origin}`, Koch 2013, Corollary 7.2):
every eigenvalue $\mu$ of `kochProjectiveEndo` along a periodic cycle outside its post-critical
set satisfies $1 < \|\mu\|$. -/
theorem kochProjectiveEndo_periodicOutside_eigenvalue (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (hdim : 2 ≤ k + (m : ℕ) - 1)
    {per : ℕ} {p : ComplexProjectiveSpace (k + (m : ℕ) - 2)}
    (hp_npc : p ∉ (kochProjectiveEndo d β hd hβd hβ1 k m hdim).postCriticalSet) {μ : ℂ}
    (hμ : (kochProjectiveEndo d β hd hβd hβ1 k m hdim).HasPeriodicEigenvalue per p μ) :
    1 < ‖μ‖ := by
  let F := kochProjectiveEndo d β hd hβd hβ1 k m hdim
  let ψ := dimVecCLE k m hdim
  have hper_pos : 1 ≤ per := by
    have hdef := hμ
    rw [PaperLib.Dynamics.ProjectivePolyEndo.hasPeriodicEigenvalue_def] at hdef
    exact hdef.1
  obtain ⟨v, hv, hp_mk, hFv, heig⟩ := F.exists_iterate_fixed_hasEigenvalue hd hμ
  have hsemi := semiconj_dimVecCLE_affineLift d β hd hβd hβ1 k m hdim
  have hper : IsPeriodicPt (kochMapG d β k m) per (ψ v) := by
    change (kochMapG d β k m)^[per] (ψ v) = ψ v
    rw [← hsemi.iterate_right per v, hFv]
  have hnpc : ψ v ∉ postCriticalSet (kochMapG d β k m) := by
    rw [dimVecCLE_mem_postCriticalSet_iff d β hd hβd hβ1 k m hdim v]
    intro hv_pc
    apply hp_npc
    rw [F.mem_postCriticalSet_iff_affineLift]
    intro v' hv' hp'
    have hmk : Projectivization.mk ℂ v hv = Projectivization.mk ℂ v' hv' := by
      rw [← hp_mk, hp']
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ v v' hv hv').mp hmk
    have hev0 : MvPolynomial.eval v (deltaHypersurfacePoly β k m hdim) = 0 :=
      (eval_deltaHypersurfacePoly_eq_zero_iff d β hd hβd hβ1 k m hdim v).mpr hv_pc
    have hev' : MvPolynomial.eval v' (deltaHypersurfacePoly β k m hdim) = 0 := by
      have hsc := (isHomogeneous_deltaHypersurfacePoly β k m hdim).eval_smul (c : ℂ) v'
      have hv_eq : (c : ℂ) • v' = v := by simpa [Units.smul_def] using hc
      rw [hv_eq, hev0] at hsc
      exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero _ c.ne_zero)
    exact (eval_deltaHypersurfacePoly_eq_zero_iff d β hd hβd hβ1 k m hdim v').mp hev'
  have hcomp : fderiv ℂ ((kochMapG d β k m)^[per]) (ψ v) ∘L ψ.toContinuousLinearMap =
      ψ.toContinuousLinearMap ∘L fderiv ℂ (F.affineLift^[per]) v := by
    have hdiff_F : Differentiable ℂ (F.affineLift^[per]) := by
      rw [← F.affineLift_iterate per]
      exact (F.iterate per).differentiable_affineLift
    have h1 : HasFDerivAt ((kochMapG d β k m)^[per] ∘ ψ)
        ((fderiv ℂ ((kochMapG d β k m)^[per]) (ψ v)).comp ψ.toContinuousLinearMap) v :=
      (differentiable_iterate_kochMapG d β k m per (ψ v)).hasFDerivAt.comp v ψ.hasFDerivAt
    have h2 : HasFDerivAt (ψ ∘ F.affineLift^[per])
        (ψ.toContinuousLinearMap.comp (fderiv ℂ (F.affineLift^[per]) v)) v :=
      ψ.hasFDerivAt.comp v (hdiff_F v).hasFDerivAt
    exact h1.unique ((hsemi.iterate_right per).comp_eq.symm ▸ h2)
  rcases heig.exists_hasEigenvector with ⟨u, hu_mem, hu0⟩
  rw [Module.End.mem_eigenspace_iff] at hu_mem
  have hG_eig : HasOrbitEigenvalue (kochMapG d β k m) per (ψ v) μ := by
    refine hasOrbitEigenvalue_iff.mpr ⟨hper_pos, hper,
      Module.End.hasEigenvalue_of_hasEigenvector (x := ψ u) ⟨?_, fun h0 ↦
        hu0 (ψ.injective (h0.trans (map_zero ψ).symm))⟩⟩
    rw [Module.End.mem_eigenspace_iff]
    change fderiv ℂ ((kochMapG d β k m)^[per]) (ψ v) (ψ u) = μ • ψ u
    have h := ContinuousLinearMap.ext_iff.mp hcomp u
    change fderiv ℂ ((kochMapG d β k m)^[per]) (ψ v) (ψ u) =
      ψ (fderiv ℂ (F.affineLift^[per]) v u) at h
    rw [h, show fderiv ℂ (F.affineLift^[per]) v u = μ • u from hu_mem, map_smul]
  exact one_lt_norm_of_hasOrbitEigenvalue_kochMapG_of_notMem_postCriticalSet
    d β hd hβd hβ1 k m hnpc hG_eig

end ProjectiveKoch

end Papers.arxiv_2110_09340

end
