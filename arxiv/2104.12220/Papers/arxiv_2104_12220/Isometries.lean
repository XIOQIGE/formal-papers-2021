module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mas, Dragan Vukotić, "Invertible
   and isometric weighted composition operators", arXiv:2104.12220,
   https://arxiv.org/abs/2104.12220, DOI: https://doi.org/10.1007/s00009-022-02071-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12220.Invertibility

import Mathlib.Analysis.Complex.Schwarz

/-!
# Surjective Isometries among Weighted Composition Operators (Theorem 2)

This module formalizes Section 3 and proves Theorem 2
of Mas and Vukotić: on a functional Banach space $X \subset \mathcal{H}(\mathbb{D})$ satisfying
Axioms **(A1)**--**(A4)** and Axiom **(A6)** ($\|f\| = |f(0)| + p(f)$ for a translation-invariant
seminorm $p$), every surjective isometric weighted composition operator $W_{F,\varphi}$ has a
unimodular constant multiplication symbol $F$ and a rotation composition symbol $\varphi$.

## Main declarations

- `Papers.arxiv_2104_12220.seminorm_unitElement_eq_zero`,
  `Papers.arxiv_2104_12220.norm_unitElement_eq_one`: under **(A2)** and **(A6)**,
  $p(\mathbf{1}) = 0$ and $\|\mathbf{1}\| = 1$.
- `Papers.arxiv_2104_12220.eq_const_of_seminorm_eq_zero`: under **(A2)** and **(A6)**,
  $p(f) = 0$ implies $f$ is constant on $\mathbb{D}$.
- `Papers.arxiv_2104_12220.IsDiskRotation`,
  `Papers.arxiv_2104_12220.diskAutomorphism_fix_zero_isRotation`: characterization of
  biholomorphic automorphisms of $\mathbb{D}$ fixing $0$ as rotations $z \mapsto c z$ ($|c| = 1$).
- `Papers.arxiv_2104_12220.surjective_isometric_wco_char`: Theorem 2.

## Source correspondence

In `main.tex`:
- Section 3 (`\label{sec-isom}`, lines 400--409): `seminorm_unitElement_eq_zero`,
  `norm_unitElement_eq_one`, `eq_const_of_seminorm_eq_zero`.
- Theorem 2 (`\label{thm-rotn}`, lines 413--444): `IsDiskRotation`,
  `diskAutomorphism_fix_zero_isRotation`, `surjective_isometric_wco_char`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12220

open Complex Metric Set Topology

/-! ### Elementary properties of Axiom (A6) and disk rotations -/

section SeminormAPI

variable {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ]
  [IsAnalyticFunctionSpace (ball (0 : ℂ) 1) X]
  {hA2 : SatisfiesAxiomA2 (ball (0 : ℂ) 1) X} {p : Seminorm ℂ X}

omit [CompleteSpace X] [IsAnalyticFunctionSpace (ball (0 : ℂ) 1) X] in
/-- Under Axiom **(A6)**, the translation-invariant seminorm vanishes on $\mathbf{1}$. -/
lemma seminorm_unitElement_eq_zero (hA6 : HasTranslationInvariantSeminorm X hA2 p) :
    p (unitElement hA2) = 0 := by
  have h := (hasTranslationInvariantSeminorm_iff.mp hA6).2 (0 : X) 1
  simpa using h

omit [CompleteSpace X] [IsAnalyticFunctionSpace (ball (0 : ℂ) 1) X] in
/-- Under Axiom **(A6)**, $\|\mathbf{1}\| = 1$. -/
lemma norm_unitElement_eq_one (hA6 : HasTranslationInvariantSeminorm X hA2 p) :
    ‖unitElement hA2‖ = 1 := by
  rw [(hasTranslationInvariantSeminorm_iff.mp hA6).1 (unitElement hA2),
    unitElement_apply_of_mem hA2 (mem_ball_self zero_lt_one),
    seminorm_unitElement_eq_zero hA6, norm_one, add_zero]

/-- Under Axiom **(A6)**, $p(f) = 0$ implies $f = f(0)\mathbf{1}$, so $f$ is constant on
$\mathbb{D}$. -/
theorem eq_const_of_seminorm_eq_zero (hA6 : HasTranslationInvariantSeminorm X hA2 p)
    {f : X} (hp : p f = 0) :
    f = f 0 • unitElement hA2 := by
  obtain ⟨hnorm_eq, htrans⟩ := hasTranslationInvariantSeminorm_iff.mp hA6
  have hzero_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hnorm : ‖f + (-f 0) • unitElement hA2‖ = 0 := by
    rw [hnorm_eq, add_apply_of_mem _ _ hzero_mem, smul_apply_of_mem _ _ hzero_mem,
      unitElement_apply_of_mem hA2 hzero_mem, htrans f (-f 0), hp]
    simp
  have hsum : f + (-f 0) • unitElement hA2 = 0 := norm_eq_zero.mp hnorm
  calc
    f = f + (-f 0) • unitElement hA2 + f 0 • unitElement hA2 := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    _ = f 0 • unitElement hA2 := by rw [hsum, zero_add]

end SeminormAPI

/-- A function $\varphi : \mathbb{C} \to \mathbb{C}$ acts as a rotation on the open unit disk
$\mathbb{D}$ if $\varphi(z) = c z$ for all $z \in \mathbb{D}$ for some $c \in \mathbb{C}$ with
$\|c\| = 1$. -/
def IsDiskRotation (φ : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = c * z

/-- Equivalence characterization of `IsDiskRotation`. -/
@[simp, grind =]
lemma isDiskRotation_iff {φ : ℂ → ℂ} :
    IsDiskRotation φ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = c * z := Iff.rfl

/-- Every biholomorphic automorphism of the open unit disk $\mathbb{D}$ fixing the origin is a
rotation on $\mathbb{D}$. -/
theorem diskAutomorphism_fix_zero_isRotation {φ : ℂ → ℂ}
    (hφ : IsDomainAutomorphism (ball (0 : ℂ) 1) φ) (hφ0 : φ 0 = 0) :
    IsDiskRotation φ := by
  obtain ⟨hφ_diff, hφ_bij, ψ, hψ_diff, hψ_bij, hinv⟩ := isDomainAutomorphism_iff.mp hφ
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hψ0 : ψ 0 = 0 := by
    have h := hinv.1 hzero
    rwa [hφ0] at h
  have hφ_closed : MapsTo φ (ball (0 : ℂ) 1) (closedBall 0 1) :=
    hφ_bij.mapsTo.mono_right ball_subset_closedBall
  have hψ_closed : MapsTo ψ (ball (0 : ℂ) 1) (closedBall 0 1) :=
    hψ_bij.mapsTo.mono_right ball_subset_closedBall
  have hnorm_eq : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ = ‖z‖ := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : ‖φ z‖ ≤ ‖z‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hφ_diff hφ_closed hφ0 hz_lt
    have hφz_lt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hz)
    have h2 : ‖ψ (φ z)‖ ≤ ‖φ z‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hψ_diff hψ_closed hψ0 hφz_lt
    rw [hinv.1 hz] at h2
    exact le_antisymm h1 h2
  let z₀ : ℂ := (1 / 2 : ℝ)
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [z₀, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hz₀_ne : z₀ ≠ 0 := by simp [z₀]
  have hdslope : ‖dslope φ 0 z₀‖ = 1 / 1 := by
    rw [dslope_of_ne φ hz₀_ne, slope_def_field, hφ0, sub_zero, sub_zero, norm_div,
      hnorm_eq z₀ hz₀_mem, div_self (norm_ne_zero_iff.mpr hz₀_ne), div_one]
  obtain ⟨C, hC_norm, hC_eq⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hφ_diff
      (by rwa [hφ0] : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1))
      ⟨z₀, hz₀_mem, hdslope⟩
  refine ⟨C, by simpa using hC_norm, fun z hz ↦ ?_⟩
  have h := hC_eq hz
  simp only [hφ0, zero_add, sub_zero, smul_eq_mul] at h
  rw [h, mul_comm]

private lemma eq_zero_of_one_add_norm_le_norm_one_add_mul {w : ℂ}
    (h : ∀ lam : ℂ, ‖lam‖ = 1 → 1 + ‖w‖ ≤ ‖1 + lam * w‖) : w = 0 := by
  by_contra hw
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw_pos.ne'
  let lam : ℂ := -(starRingEnd ℂ w) / (‖w‖ : ℂ)
  have hlam_norm : ‖lam‖ = 1 := by
    simp only [lam, norm_div, norm_neg, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hnw_pos.le]
    exact div_self hnw_pos.ne'
  have hlam_mul : lam * w = -(‖w‖ : ℂ) := by
    calc
      lam * w = -((starRingEnd ℂ w * w) / (‖w‖ : ℂ)) := by simp only [lam]; ring
      _ = -(((‖w‖ : ℂ) ^ 2) / (‖w‖ : ℂ)) := by rw [Complex.conj_mul']
      _ = -(‖w‖ : ℂ) := by field_simp [hnw_ne]
  have h1 : 1 + ‖w‖ ≤ ‖1 + lam * w‖ := h lam hlam_norm
  rw [hlam_mul, ← sub_eq_add_neg] at h1
  have hsub : (1 : ℂ) - (‖w‖ : ℂ) = ((1 - ‖w‖ : ℝ) : ℂ) := by push_cast; rfl
  rw [hsub, Complex.norm_real, Real.norm_eq_abs] at h1
  have habs : |1 - ‖w‖| < 1 + ‖w‖ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-! ### Theorem 2 -/

section Theorem2

variable {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FunLike X ℂ ℂ]
  [IsAnalyticFunctionSpace (ball (0 : ℂ) 1) X]

/-- **Theorem 2**: Let $X \subset \mathcal{H}(\mathbb{D})$ be a functional
Banach space of the open unit disk satisfying Axioms **(A1)**--**(A4)** and Axiom **(A6)**
($\|f\| = |f(0)| + p(f)$ with translation-invariant seminorm $p$). If $W_{F,\varphi}$ is a
surjective linear isometry on $X$, then $F$ is a unimodular constant on $\mathbb{D}$ and
$\varphi$ is a rotation of $\mathbb{D}$. -/
theorem surjective_isometric_wco_char
    {hA2 : SatisfiesAxiomA2 (ball (0 : ℂ) 1) X}
    (hA3 : SatisfiesAxiomA3 (ball (0 : ℂ) 1) X)
    (hA4 : SatisfiesAxiomA4 (ball (0 : ℂ) 1) X)
    {p : Seminorm ℂ X} (hA6 : HasTranslationInvariantSeminorm X hA2 p)
    {F φ : ℂ → ℂ} {T : X →L[ℂ] X}
    (hT : IsWeightedCompositionOp (ball (0 : ℂ) 1) X F φ T)
    (hSurj : Function.Surjective T) (hIso : ∀ f : X, ‖T f‖ = ‖f‖) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = c) ∧ IsDiskRotation φ := by
  obtain ⟨hnorm_eq, htrans⟩ := hasTranslationInvariantSeminorm_iff.mp hA6
  obtain ⟨_, _, hφ_maps, hTeval⟩ := isWeightedCompositionOp_iff.mp hT
  have hD : IsBoundedPlanarDomain (ball (0 : ℂ) 1) := isBoundedPlanarDomain_ball
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  obtain ⟨hφ_auto, hF_ne, _⟩ := invertible_wco_part_a hD hA2 hA3 hA4 hT hSurj
  have hF0_ne : F 0 ≠ 0 := hF_ne 0 hzero
  let oneX : X := unitElement hA2
  let chiX : X := shiftElement hA3 oneX
  have hone_norm : ‖oneX‖ = 1 := norm_unitElement_eq_one hA6
  have hchi0 : chiX 0 = 0 := by
    simp [chiX, shiftElement_apply_of_mem hA3 _ hzero]
  have hp_chi : p chiX = ‖chiX‖ := by
    have h := hnorm_eq chiX
    rw [hchi0, norm_zero, zero_add] at h
    exact h.symm
  have hφ0_bound : ∀ lam : ℂ, ‖lam‖ = 1 → 1 + ‖φ 0‖ ≤ ‖1 + lam * φ 0‖ := by
    intro lam hlam
    let flam : X := oneX + lam • chiX
    have hflam0 : flam 0 = 1 := by
      dsimp only [flam, oneX]
      rw [add_apply_of_mem _ _ hzero, smul_apply_of_mem _ _ hzero,
        unitElement_apply_of_mem hA2 hzero, hchi0, mul_zero, add_zero]
    have hp_flam : p flam = ‖chiX‖ := by
      have hcomm : flam = lam • chiX + (1 : ℂ) • oneX := by
        simp [flam, add_comm]
      rw [hcomm, htrans (lam • chiX) 1, map_smul_eq_mul, hlam, one_mul, hp_chi]
    have hflam_norm : ‖flam‖ = 1 + ‖chiX‖ := by
      rw [hnorm_eq flam, hflam0, norm_one, hp_flam]
    have hTflam : T flam = T oneX + lam • T chiX := by
      dsimp only [flam]
      rw [map_add, map_smul]
    have htri : 1 + ‖chiX‖ ≤ ‖T oneX + lam • T chiX‖ := by
      calc
        1 + ‖chiX‖ = ‖flam‖ := hflam_norm.symm
        _ = ‖T flam‖ := (hIso flam).symm
        _ ≤ ‖T oneX + lam • T chiX‖ := le_of_eq (congrArg norm hTflam)
    have hupper : ‖T oneX + lam • T chiX‖ ≤ 1 + ‖chiX‖ := by
      calc
        ‖T oneX + lam • T chiX‖ ≤ ‖T oneX‖ + ‖lam • T chiX‖ := norm_add_le _ _
        _ = ‖oneX‖ + ‖lam‖ * ‖T chiX‖ := by rw [hIso oneX, norm_smul]
        _ = 1 + ‖chiX‖ := by rw [hone_norm, hlam, one_mul, hIso chiX]
    have heq_norm : ‖T oneX + lam • T chiX‖ = ‖T oneX‖ + ‖lam • T chiX‖ := by
      rw [hIso oneX, norm_smul, hlam, one_mul, hIso chiX, hone_norm]
      exact le_antisymm hupper htri
    rw [hnorm_eq (T oneX + lam • T chiX), hnorm_eq (T oneX), hnorm_eq (lam • T chiX)] at heq_norm
    have hp_sub : p (T oneX + lam • T chiX) ≤ p (T oneX) + p (lam • T chiX) :=
      map_add_le_add p _ _
    have h0_ineq : ‖(T oneX) 0‖ + ‖(lam • T chiX) 0‖ ≤ ‖(T oneX + lam • T chiX) 0‖ := by
      linarith
    have hTone0 : (T oneX) 0 = F 0 := by
      rw [hTeval oneX hzero]
      simp [oneX, hφ_maps hzero]
    have hTchi0 : (T chiX) 0 = F 0 * φ 0 := by
      rw [hTeval chiX hzero]
      simp [chiX, shiftElement_apply_of_mem hA3 _ (hφ_maps hzero), oneX,
        unitElement_apply_of_mem hA2 (hφ_maps hzero)]
    rw [add_apply_of_mem _ _ hzero, smul_apply_of_mem _ _ hzero, hTone0, hTchi0] at h0_ineq
    have hfactor : F 0 + lam * (F 0 * φ 0) = F 0 * (1 + lam * φ 0) := by ring
    rw [hfactor, norm_mul, norm_mul, norm_mul, hlam, one_mul] at h0_ineq
    have hF0_pos : 0 < ‖F 0‖ := norm_pos_iff.mpr hF0_ne
    nlinarith
  have hφ0 : φ 0 = 0 := eq_zero_of_one_add_norm_le_norm_one_add_mul hφ0_bound
  have hrot : IsDiskRotation φ := diskAutomorphism_fix_zero_isRotation hφ_auto hφ0
  obtain ⟨f₀, hf₀⟩ := hSurj oneX
  have hf₀_eval : F 0 * f₀ 0 = 1 := by
    have heq : (T f₀) 0 = oneX 0 := congrArg (fun g : X ↦ g 0) hf₀
    rw [hTeval f₀ hzero, hφ0, unitElement_apply_of_mem hA2 hzero] at heq
    exact heq
  have hf₀0_le : ‖f₀ 0‖ ≤ 1 := by
    have hle : ‖f₀ 0‖ ≤ ‖f₀‖ := by
      have h := hnorm_eq f₀
      have hp0 : 0 ≤ p f₀ := apply_nonneg p f₀
      linarith
    calc
      ‖f₀ 0‖ ≤ ‖f₀‖ := hle
      _ = ‖T f₀‖ := (hIso f₀).symm
      _ = ‖oneX‖ := by rw [hf₀]
      _ = 1 := hone_norm
  have hF0_le : ‖F 0‖ ≤ 1 := by
    have hle : ‖(T oneX) 0‖ ≤ ‖T oneX‖ := by
      have h := hnorm_eq (T oneX)
      have hp0 : 0 ≤ p (T oneX) := apply_nonneg p (T oneX)
      linarith
    have hTone0 : (T oneX) 0 = F 0 := by
      rw [hTeval oneX hzero]
      simp [oneX, hφ_maps hzero]
    rw [hTone0, hIso oneX, hone_norm] at hle
    exact hle
  have hF0_norm : ‖F 0‖ = 1 := by
    have hprod : ‖F 0‖ * ‖f₀ 0‖ = 1 := by
      rw [← norm_mul, hf₀_eval, norm_one]
    nlinarith [norm_nonneg (F 0), norm_nonneg (f₀ 0)]
  have hp_Tone : p (T oneX) = 0 := by
    have h := hnorm_eq (T oneX)
    have hTone0 : (T oneX) 0 = F 0 := by
      rw [hTeval oneX hzero]
      simp [oneX, hφ_maps hzero]
    rw [hIso oneX, hone_norm, hTone0, hF0_norm] at h
    linarith
  have hTone_const : T oneX = (T oneX) 0 • oneX :=
    eq_const_of_seminorm_eq_zero hA6 hp_Tone
  refine ⟨⟨F 0, hF0_norm, fun z hz ↦ ?_⟩, hrot⟩
  have hev : (T oneX) z = ((T oneX) 0 • oneX) z := congrArg (fun g : X ↦ g z) hTone_const
  rw [hTeval oneX hz, unitElement_apply_of_mem hA2 (hφ_maps hz), mul_one,
    smul_apply_of_mem _ _ hz, unitElement_apply_of_mem hA2 hz, mul_one,
    hTeval oneX hzero, unitElement_apply_of_mem hA2 (hφ_maps hzero), mul_one] at hev
  exact hev

end Theorem2

end Papers.arxiv_2104_12220
