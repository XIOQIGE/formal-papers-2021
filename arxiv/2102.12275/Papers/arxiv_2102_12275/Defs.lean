module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Slice Geometry for `arXiv:2102.12275v1`

This module defines the support endpoints (`rhoPos`, `rhoNeg`), line chord length
(`chordLength`), planar chord length (`planarChordLength`), horizontal slice endpoints
(`chordLeft`, `chordRight`), solid side volumes (`solidVolumePos`, `solidVolumeNeg`), smooth
semi-algebraic boundary predicate (`IsSmoothSemiAlgebraicBoundary`), and local
radical-polynomial chord hypothesis (`HasRadicalPolynomialChords`) for Mark Agranovsky's paper
*"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`), proved under
standard Lean axioms.

## Main declarations

- `rhoPos`, `rhoNeg`: signed support endpoints in direction `ξ`, connected to
  `ConvexBody.innerSupportFun`.
- `chordLength`, `planarChordLength`, `chordLeft`, `chordRight`: 1D Lebesgue chord length,
  planar Radon slice chord length, convexity/concavity and continuity of slice endpoints.
- `solidVolumePos`, `solidVolumeNeg`: half-space area functions, Abel integral formulas, and
  fundamental-theorem derivatives `solidVolumePos_hasDerivAt` / `solidVolumeNeg_hasDerivAt`.
- `IsSmoothSemiAlgebraicBoundary`, `HasRadicalPolynomialChords`, and
  `HasRadicalPolynomialChords.exists_poly_planarChordLength_Ioo`: global polynomial gluing on
  `(rhoNeg K ξ, rhoPos K ξ)`.
- Positive witness on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`
  (`isConvexBody_closedBall_zero_one_two`, `isSmoothSemiAlgebraicBoundary_closedBall_zero_one_two`,
  `hasRadicalPolynomialChords_closedBall_zero_one_two`, `closedBall_zero_one_witness`) and negative
  witness on `ConvexBody.unitSquareEuclideanFinTwo`.
-/

public section

namespace Papers.arxiv_2102_12275

open InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Pointwise Polynomial RealInnerProductSpace

/-! ### 1. Support endpoints `rhoPos` and `rhoNeg` -/

section SupportEndpoints

variable {n : ℕ}

/-- Upper support endpoint $\rho_+(\xi) = \sup_{x \in K} \langle x, \xi \rangle$. -/
noncomputable def rhoPos (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K)

/-- Lower support endpoint $\rho_-(\xi) = \inf_{x \in K} \langle x, \xi \rangle$. -/
noncomputable def rhoNeg (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K)

/-- Function-level definitional equality for `rhoPos`. -/
theorem rhoPos_def (K : Set (EuclideanSpace ℝ (Fin n))) :
    rhoPos K = fun ξ ↦ sSup ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by rfl

/-- Pointwise definitional equality for `rhoPos`. -/
theorem rhoPos_apply (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    rhoPos K ξ = sSup ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by rfl

/-- Function-level definitional equality for `rhoNeg`. -/
theorem rhoNeg_def (K : Set (EuclideanSpace ℝ (Fin n))) :
    rhoNeg K = fun ξ ↦ sInf ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by rfl

/-- Pointwise definitional equality for `rhoNeg`. -/
theorem rhoNeg_apply (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    rhoNeg K ξ = sInf ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by rfl

private lemma image_inner_neg (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (fun x ↦ ⟪x, -ξ⟫_ℝ) '' K = -((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by
  ext r; simp only [mem_image, mem_neg, inner_neg_right]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

/-- Reversal symmetry $\rho_+(-\xi) = -\rho_-(\xi)$. -/
theorem rhoPos_neg (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : rhoPos K (-ξ) = -rhoNeg K ξ := by
  rw [rhoPos_apply, rhoNeg_apply, image_inner_neg, Real.sSup_neg]

/-- Reversal symmetry $\rho_-(-\xi) = -\rho_+(\xi)$. -/
theorem rhoNeg_neg (K : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : rhoNeg K (-ξ) = -rhoPos K ξ := by
  rw [rhoNeg_apply, rhoPos_apply, image_inner_neg, Real.sInf_neg]

/-- `rhoPos` agrees with `ConvexBody.innerSupportFun` for any convex body. -/
theorem rhoPos_eq_innerSupportFun {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) (ξ : EuclideanSpace ℝ (Fin n)) :
    rhoPos K ξ = hK.toConvexBody.innerSupportFun ξ := by
  rw [rhoPos_apply, ConvexBody.innerSupportFun_def, hK.coe_toConvexBody]

/-- `rhoNeg` equals `-innerSupportFun (-ξ)` for any convex body. -/
theorem rhoNeg_eq_neg_innerSupportFun {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) (ξ : EuclideanSpace ℝ (Fin n)) :
    rhoNeg K ξ = -hK.toConvexBody.innerSupportFun (-ξ) := by
  rw [← rhoPos_eq_innerSupportFun hK, rhoPos_neg, neg_neg]

/-- Translation law $\rho_{v + K}(\xi) = \langle v, \xi \rangle + \rho_K(\xi)$. -/
theorem rhoPos_vadd {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) (v ξ : EuclideanSpace ℝ (Fin n)) :
    rhoPos (v +ᵥ K) ξ = ⟪v, ξ⟫_ℝ + rhoPos K ξ := by
  have hcoe : ((v +ᵥ hK.toConvexBody : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) =
      v +ᵥ K := by rw [ConvexBody.coe_vadd, hK.coe_toConvexBody]
  have h1 := ConvexBody.innerSupportFun_vadd v hK.toConvexBody ξ
  rw [ConvexBody.innerSupportFun_def, hcoe] at h1
  simpa [rhoPos_eq_innerSupportFun hK, rhoPos_apply] using h1

/-- Translation law for $\rho_-$:
$\rho_{-, v + K}(\xi) = \langle v, \xi \rangle + \rho_{-, K}(\xi)$. -/
theorem rhoNeg_vadd {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) (v ξ : EuclideanSpace ℝ (Fin n)) :
    rhoNeg (v +ᵥ K) ξ = ⟪v, ξ⟫_ℝ + rhoNeg K ξ := by
  have h := rhoPos_vadd hK v (-ξ)
  rw [rhoPos_neg, rhoPos_neg, inner_neg_right] at h; linarith

/-- Linear isometry image formula for `rhoPos`. -/
theorem rhoPos_linearIsometryEquiv_image (K : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    rhoPos (e '' K) ξ = rhoPos K (e.symm ξ) := by
  rw [rhoPos_apply, rhoPos_apply]; congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦
      ⟨x, hx, by rw [← e.inner_map_map x (e.symm ξ), e.apply_symm_apply]; exact hr⟩,
    fun ⟨x, hx, hr⟩ ↦
      ⟨e x, ⟨x, hx, rfl⟩, by rw [← e.apply_symm_apply ξ, e.inner_map_map]; exact hr⟩⟩

/-- Linear isometry image formula for `rhoNeg`. -/
theorem rhoNeg_linearIsometryEquiv_image (K : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    rhoNeg (e '' K) ξ = rhoNeg K (e.symm ξ) := by
  have h := rhoPos_linearIsometryEquiv_image K e (-ξ)
  rw [rhoPos_neg, map_neg, rhoPos_neg] at h; linarith

/-- Every point $x \in K$ has inner product $\langle x, \xi \rangle$ in
$[\rho_-(\xi), \rho_+(\xi)]$. -/
theorem inner_mem_Icc_of_mem {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪x, ξ⟫_ℝ ∈ Icc (rhoNeg K ξ) (rhoPos K ξ) := by
  refine ⟨?_, ?_⟩
  · rw [rhoNeg_eq_neg_innerSupportFun hK]
    have hle := hK.toConvexBody.inner_le_innerSupportFun (-ξ) (hK.mem_toConvexBody_iff.mpr hx)
    rw [inner_neg_right] at hle; linarith
  · rw [rhoPos_eq_innerSupportFun hK]
    exact hK.toConvexBody.inner_le_innerSupportFun ξ (hK.mem_toConvexBody_iff.mpr hx)

/-- Interior points of a convex body have inner products strictly inside
$(\rho_-(\xi), \rho_+(\xi))$ whenever $\xi \neq 0$. -/
theorem mem_interior_inner_mem_Ioo {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior K)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ⟪x, ξ⟫_ℝ ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let δ : ℝ := r / (2 * ‖ξ‖)
  have hδ : 0 < δ := by positivity
  have hnorm : ‖δ • ξ‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    calc δ * ‖ξ‖ = r / 2 := by dsimp [δ]; field_simp
      _ < r := half_lt_self hr
  have hx_pos : x + δ • ξ ∈ K :=
    interior_subset (hball (by simpa [Metric.mem_ball, dist_self_add_left] using hnorm))
  have hx_neg : x - δ • ξ ∈ K := interior_subset (hball (by
    simpa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm))
  have h1 := (inner_mem_Icc_of_mem hK hx_neg ξ).1
  have h2 := (inner_mem_Icc_of_mem hK hx_pos ξ).2
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h2
  have hstep : 0 < δ * ‖ξ‖ ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- For any convex body and nonzero direction $\xi$, $\rho_-(\xi) < \rho_+(\xi)$. -/
theorem rhoNeg_lt_rhoPos {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rhoNeg K ξ < rhoPos K ξ := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  have h := mem_interior_inner_mem_Ioo hK hx₀ hξ
  exact h.1.trans h.2

/-- For $\xi \neq 0$, $\rho_+(\xi)$ is attained at a frontier point of $K$. -/
theorem exists_mem_frontier_inner_eq_rhoPos {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∃ x ∈ frontier K, ⟪x, ξ⟫_ℝ = rhoPos K ξ := by
  obtain ⟨x, hx, hval⟩ := hK.toConvexBody.exists_mem_inner_eq_innerSupportFun ξ
  rw [← rhoPos_eq_innerSupportFun hK] at hval
  refine ⟨x, ⟨subset_closure (hK.mem_toConvexBody_iff.mp hx), fun hx_int ↦ ?_⟩, hval⟩
  linarith [(mem_interior_inner_mem_Ioo hK hx_int hξ).2]

/-- For $\xi \neq 0$, $\rho_-(\xi)$ is attained at a frontier point of $K$. -/
theorem exists_mem_frontier_inner_eq_rhoNeg {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∃ x ∈ frontier K, ⟪x, ξ⟫_ℝ = rhoNeg K ξ := by
  obtain ⟨x, hx, hval⟩ := hK.toConvexBody.exists_mem_inner_eq_innerSupportFun (-ξ)
  have hval' : ⟪x, ξ⟫_ℝ = rhoNeg K ξ := by
    rw [rhoNeg_eq_neg_innerSupportFun hK, ← hval, inner_neg_right, neg_neg]
  refine ⟨x, ⟨subset_closure (hK.mem_toConvexBody_iff.mp hx), fun hx_int ↦ ?_⟩, hval'⟩
  linarith [(mem_interior_inner_mem_Ioo hK hx_int hξ).1]

/-- Continuity of the upper support endpoint $\xi \mapsto \rho_+(\xi)$. -/
theorem continuous_rhoPos {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) : Continuous (rhoPos K) := by
  have heq : rhoPos K = fun ξ ↦ hK.toConvexBody.supportFun (toDual ℝ _ ξ) := by
    ext ξ; rw [rhoPos_eq_innerSupportFun hK, ConvexBody.innerSupportFun_eq_supportFun_toDual]
  rw [heq]
  set C := sSup ((‖·‖) '' K)
  have hC : 0 ≤ C := by
    have h0 := hK.toConvexBody.sSup_norm_image_nonneg; rwa [hK.coe_toConvexBody] at h0
  refine continuous_iff_continuousAt.mpr fun ξ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), by positivity, fun {ξ} hξ ↦ ?_⟩
  have hsub := hK.toConvexBody.abs_supportFun_sub_le (toDual ℝ _ ξ) (toDual ℝ _ ξ₀)
  have hnorm : ‖toDual ℝ (EuclideanSpace ℝ (Fin n)) ξ -
      toDual ℝ (EuclideanSpace ℝ (Fin n)) ξ₀‖ = dist ξ ξ₀ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, dist_eq_norm]
  rw [hnorm, hK.coe_toConvexBody] at hsub
  rw [Real.dist_eq]
  calc |hK.toConvexBody.supportFun (toDual ℝ _ ξ) -
        hK.toConvexBody.supportFun (toDual ℝ _ ξ₀)|
      ≤ C * dist ξ ξ₀ := hsub
    _ ≤ C * (ε / (C + 1)) := by gcongr
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; exact lt_add_one C
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Continuity of the lower support endpoint $\xi \mapsto \rho_-(\xi)$. -/
theorem continuous_rhoNeg {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) : Continuous (rhoNeg K) := by
  have hfun : rhoNeg K = fun ξ ↦ -rhoPos K (-ξ) := by ext ξ; rw [← rhoNeg_neg, neg_neg]
  rw [hfun]; exact (continuous_rhoPos hK).comp continuous_neg |>.neg

/-- Every level $t \in (\rho_-(\xi), \rho_+(\xi))$ is attained at an interior point of $K$. -/
theorem exists_mem_interior_inner_eq {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    ∃ x ∈ interior K, ⟪x, ξ⟫_ℝ = t := by
  obtain ⟨x_hi, hx_hi_fr, hval_hi⟩ := exists_mem_frontier_inner_eq_rhoPos hK hξ
  obtain ⟨x_lo, hx_lo_fr, hval_lo⟩ := exists_mem_frontier_inner_eq_rhoNeg hK hξ
  have hcl : K ⊆ closure (interior K) := by
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
      hK.isClosed.closure_eq]
  have hfr : frontier K ⊆ K := fun _ hx ↦ hK.isClosed.closure_eq ▸ frontier_subset_closure hx
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ξ⟫_ℝ) := by fun_prop
  obtain ⟨y₁, hy₁_gt, hy₁_int⟩ := mem_closure_iff_nhds.mp (hcl (hfr hx_hi_fr)) _
    ((isOpen_lt continuous_const hcont).mem_nhds (by simpa [hval_hi] using ht.2))
  obtain ⟨y₀, hy₀_lt, hy₀_int⟩ := mem_closure_iff_nhds.mp (hcl (hfr hx_lo_fr)) _
    ((isOpen_lt hcont continuous_const).mem_nhds (by simpa [hval_lo] using ht.1))
  have hden : 0 < ⟪y₁, ξ⟫_ℝ - ⟪y₀, ξ⟫_ℝ := by
    linarith [mem_ofPred_eq.mp hy₁_gt, mem_ofPred_eq.mp hy₀_lt]
  let θ : ℝ := (t - ⟪y₀, ξ⟫_ℝ) / (⟪y₁, ξ⟫_ℝ - ⟪y₀, ξ⟫_ℝ)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [mem_ofPred_eq.mp hy₀_lt]) hden.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by
    linarith [mem_ofPred_eq.mp hy₁_gt]))
  refine ⟨(1 - θ) • y₀ + θ • y₁, hK.convex.interior hy₀_int hy₁_int hθ1 hθ0 (by ring), ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  dsimp [θ]; field_simp [hden.ne']; ring

end SupportEndpoints

/-! ### 2. Chord length, planar chord length, and horizontal slice endpoints -/

section ChordLength

/-- The 1D Lebesgue length of the intersection of `K` with the affine line `p₀ + ℝ • v`. -/
noncomputable def chordLength {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volume : Measure ℝ).real {s : ℝ | p₀ + s • v ∈ K}

/-- Function-level definitional equality for `chordLength`. -/
theorem chordLength_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    chordLength K = fun p₀ v ↦ (volume : Measure ℝ).real {s : ℝ | p₀ + s • v ∈ K} := by rfl

/-- Pointwise definitional equality for `chordLength`. -/
theorem chordLength_apply {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ v : EuclideanSpace ℝ (Fin n)) :
    chordLength K p₀ v = (volume : Measure ℝ).real {s : ℝ | p₀ + s • v ∈ K} := by rfl

/-- Chord length is always nonnegative. -/
theorem chordLength_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ v : EuclideanSpace ℝ (Fin n)) : 0 ≤ chordLength K p₀ v := by
  rw [chordLength_apply, Measure.real_def]; exact ENNReal.toReal_nonneg

/-- Reversing the direction vector `v` preserves `chordLength`. -/
theorem chordLength_neg_dir {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ v : EuclideanSpace ℝ (Fin n)) :
    chordLength K p₀ (-v) = chordLength K p₀ v := by
  rw [chordLength_apply, chordLength_apply]
  let negEquiv : ℝ ≃ₗᵢ[ℝ] ℝ :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun c x ↦ by simp, norm_map' := norm_neg }
  have hpre : {s : ℝ | p₀ + s • (-v) ∈ K} = negEquiv ⁻¹' {s : ℝ | p₀ + s • v ∈ K} := by
    ext s; simp [negEquiv, smul_neg, neg_smul]
  have heq : (volume : Measure ℝ) (negEquiv ⁻¹' {s : ℝ | p₀ + s • v ∈ K}) =
      (volume : Measure ℝ) {s : ℝ | p₀ + s • v ∈ K} :=
    negEquiv.measurePreserving.measure_preimage_emb
      negEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding _
  rw [hpre, Measure.real_def, heq, ← Measure.real_def]

/-- Shifting the basepoint along the direction `v` preserves `chordLength`. -/
theorem chordLength_add_smul {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    chordLength K (p₀ + c • v) v = chordLength K p₀ v := by
  rw [chordLength_apply, chordLength_apply]
  have hpre : {s : ℝ | (p₀ + c • v) + s • v ∈ K} =
      (fun s : ℝ ↦ s + c) ⁻¹' {s : ℝ | p₀ + s • v ∈ K} := by
    ext s; simp only [mem_preimage, mem_ofPred_eq]
    rw [show (p₀ + c • v) + s • v = p₀ + (s + c) • v by module]
  rw [hpre, Measure.real_def,
    (measurePreserving_add_right (volume : Measure ℝ) c).measure_preimage_emb
      (MeasurableEquiv.addRight c).measurableEmbedding, ← Measure.real_def]

/-- Translating `K` by `a` shifts the basepoint by `-a`. -/
theorem chordLength_vadd {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (p₀ v : EuclideanSpace ℝ (Fin n)) :
    chordLength (a +ᵥ K) p₀ v = chordLength K (p₀ - a) v := by
  rw [chordLength_apply, chordLength_apply]; congr 1; ext s
  simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [show -a + (p₀ + s • v) = (p₀ - a) + s • v by abel]

/-- An affine isometry preserves `chordLength`. -/
theorem chordLength_affineIsometryEquiv_image {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ v : EuclideanSpace ℝ (Fin n)) :
    chordLength (e '' K) (e p₀) (e.linearIsometryEquiv v) = chordLength K p₀ v := by
  rw [chordLength_apply, chordLength_apply]; congr 1; ext s; simp only [mem_ofPred_eq]
  have he : e (p₀ + s • v) = e p₀ + s • e.linearIsometryEquiv v := by
    rw [add_comm p₀ (s • v), ← vadd_eq_add, e.map_vadd, vadd_eq_add, map_smul, add_comm]
  rw [← he]; exact e.injective.mem_set_image

/-- Planar chord length $A_K(\xi, t) = \mathrm{chordLength}(K, t\xi, \xi^\perp)$. -/
noncomputable def planarChordLength (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  chordLength K (t • ξ) (perpUnit2 ξ)

/-- Function-level definitional equality for `planarChordLength`. -/
theorem planarChordLength_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    planarChordLength K ξ = fun t ↦ chordLength K (t • ξ) (perpUnit2 ξ) := by rfl

/-- Pointwise definitional equality for `planarChordLength`. -/
@[simp]
theorem planarChordLength_apply (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarChordLength K ξ t = chordLength K (t • ξ) (perpUnit2 ξ) := by rfl

/-- Planar chord length is nonnegative. -/
theorem planarChordLength_nonneg (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : 0 ≤ planarChordLength K ξ t :=
  chordLength_nonneg K (t • ξ) (perpUnit2 ξ)

private lemma perpUnit2_neg (ξ : EuclideanSpace ℝ (Fin 2)) :
    perpUnit2 (-ξ) = -perpUnit2 ξ := by
  ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]

/-- Antipodal symmetry $A_K(-\xi, -t) = A_K(\xi, t)$. -/
theorem planarChordLength_neg (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarChordLength K (-ξ) (-t) = planarChordLength K ξ t := by
  rw [planarChordLength_apply, planarChordLength_apply, neg_smul_neg, perpUnit2_neg,
    chordLength_neg_dir]

private lemma eq_inner_smul_add_perpUnit2 {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, ξ⟫_ℝ • ξ + ⟪v, perpUnit2 ξ⟫_ℝ • perpUnit2 ξ := by
  have h1 : ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 = 1 := by
    have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hin₁ : ⟪v, ξ⟫_ℝ = v.ofLp 0 * ξ.ofLp 0 + v.ofLp 1 * ξ.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hin₂ : ⟪v, perpUnit2 ξ⟫_ℝ = -v.ofLp 0 * ξ.ofLp 1 + v.ofLp 1 * ξ.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  ext i; fin_cases i
  · simp [hin₁, hin₂, perpUnit2_ofLp_zero]; linear_combination -v.ofLp 0 * h1
  · simp [hin₁, hin₂, perpUnit2_ofLp_one]; linear_combination -v.ofLp 1 * h1

/-- Translation law for `planarChordLength` along unit normal `ξ`:
$A_{v + K}(\xi, t) = A_K(\xi, t - \langle v, \xi \rangle)$. -/
theorem planarChordLength_vadd (K : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    planarChordLength (v +ᵥ K) ξ t = planarChordLength K ξ (t - ⟪v, ξ⟫_ℝ) := by
  rw [planarChordLength_apply, planarChordLength_apply, chordLength_vadd]
  have hdec : t • ξ - v = (t - ⟪v, ξ⟫_ℝ) • ξ + (-⟪v, perpUnit2 ξ⟫_ℝ) • perpUnit2 ξ := by
    conv_lhs => rw [eq_inner_smul_add_perpUnit2 hξ v]
    module
  rw [hdec, chordLength_add_smul]

/-- For a convex body $K \subset \mathbb{R}^2$ and unit $\xi$, `planarChordLength` agrees with
the real part of `MeasureTheory.radonTransform` of $\mathbf{1}_K$. -/
theorem planarChordLength_eq_radonTransform_re {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    planarChordLength K ξ t =
      (radonTransform (Set.indicator K (fun _ ↦ (1 : ℂ))) ξ t).re := by
  rw [radonTransform_two_eq_integral _ ξ hξ t]
  let S : Set ℝ := {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K}
  have hS_closed : IsClosed S :=
    hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hind : (fun s : ℝ ↦ Set.indicator K (fun _ ↦ (1 : ℂ)) (t • ξ + s • perpUnit2 ξ)) =
      fun s ↦ (RCLike.ofReal (K := ℂ) (S.indicator (1 : ℝ → ℝ) s)) := by
    ext s; rw [RCLike.ofReal_eq_complex_ofReal]
    by_cases hs : s ∈ S
    · have : t • ξ + s • perpUnit2 ξ ∈ K := hs; simp [S, hs, this]
    · have : t • ξ + s • perpUnit2 ξ ∉ K := hs; simp [S, hs, this]
  rw [hind, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
    integral_indicator_one hS_closed.measurableSet, planarChordLength_apply, chordLength_apply]

private lemma inner_line_point {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t s : ℝ) :
    ⟪t • ξ + s • perpUnit2 ξ, ξ⟫_ℝ = t := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
    inner_perpUnit2_left, mul_zero, add_zero]

/-- For $t < \rho_-(\xi)$ with $\|\xi\| = 1$, the chord length vanishes. -/
theorem planarChordLength_eq_zero_of_lt_rhoNeg {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t < rhoNeg K ξ) :
    planarChordLength K ξ t = 0 := by
  rw [planarChordLength_apply, chordLength_apply]
  have hempty : {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hmem
    linarith [(inner_mem_Icc_of_mem hK hmem ξ).1, inner_line_point hξ t s]
  rw [hempty, measureReal_empty]

/-- For $\rho_+(\xi) < t$ with $\|\xi\| = 1$, the chord length vanishes. -/
theorem planarChordLength_eq_zero_of_rhoPos_lt {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : rhoPos K ξ < t) :
    planarChordLength K ξ t = 0 := by
  rw [planarChordLength_apply, chordLength_apply]
  have hempty : {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hmem
    linarith [(inner_mem_Icc_of_mem hK hmem ξ).2, inner_line_point hξ t s]
  rw [hempty, measureReal_empty]

/-- Left endpoint of the horizontal slice `t • ξ + s • perpUnit2 ξ ∈ K`. -/
noncomputable def chordLeft (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  sInf {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K}

/-- Right endpoint of the horizontal slice `t • ξ + s • perpUnit2 ξ ∈ K`. -/
noncomputable def chordRight (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  sSup {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K}

/-- Function-level definitional equality for `chordLeft`. -/
theorem chordLeft_def (K : Set (EuclideanSpace ℝ (Fin 2))) (ξ : EuclideanSpace ℝ (Fin 2)) :
    chordLeft K ξ = fun t ↦ sInf {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} := by rfl

/-- Pointwise definitional equality for `chordLeft`. -/
theorem chordLeft_apply (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordLeft K ξ t = sInf {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} := by rfl

/-- Function-level definitional equality for `chordRight`. -/
theorem chordRight_def (K : Set (EuclideanSpace ℝ (Fin 2))) (ξ : EuclideanSpace ℝ (Fin 2)) :
    chordRight K ξ = fun t ↦ sSup {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} := by rfl

/-- Pointwise definitional equality for `chordRight`. -/
theorem chordRight_apply (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordRight K ξ t = sSup {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} := by rfl

private lemma slice_bdd_and_convex {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    BddBelow {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} ∧
      BddAbove {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} ∧
      IsClosed {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    exact (norm_nonneg x₀).trans (by simpa [dist_zero_right] using hR hx₀)
  have hbdd : ∀ s, t • ξ + s • perpUnit2 ξ ∈ K → |s| ≤ R := fun s hs ↦ by
    have hnorm : ‖t • ξ + s • perpUnit2 ξ‖ ≤ R := by simpa [dist_zero_right] using hR hs
    have hsq : ‖t • ξ + s • perpUnit2 ξ‖ ^ 2 = t ^ 2 + s ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_right,
        norm_smul, norm_smul, norm_perpUnit2, hξ, RCLike.conj_to_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; ring
    have hsq_le : s ^ 2 ≤ R ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (t • ξ + s • perpUnit2 ξ)]) hnorm
      linarith [sq_nonneg t]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hR_nonneg)
  exact ⟨⟨-R, fun s hs ↦ (abs_le.mp (hbdd s hs)).1⟩, ⟨R, fun s hs ↦ (abs_le.mp (hbdd s hs)).2⟩,
    hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))⟩

private lemma slice_interior_eq_Ioo {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    let U := {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ interior K}
    U = Ioo (sInf U) (sSup U) ∧ sInf U < sSup U ∧
      {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} = Icc (sInf U) (sSup U) := by
  intro U
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  obtain ⟨x₀, hx₀_int, hx₀_eq⟩ := exists_mem_interior_inner_eq hK hξ_ne ht
  let s₀ : ℝ := ⟪x₀, perpUnit2 ξ⟫_ℝ
  have hs₀ : s₀ ∈ U := by
    change t • ξ + s₀ • perpUnit2 ξ ∈ interior K
    have hx₀_dec := eq_inner_smul_add_perpUnit2 hξ x₀
    rw [hx₀_eq] at hx₀_dec; simpa [s₀, ← hx₀_dec] using hx₀_int
  have hU_open : IsOpen U :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨hS_bb, hS_ba, hS_cl⟩ := slice_bdd_and_convex hK hξ t
  have hU_sub : U ⊆ {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} :=
    fun s (hs : t • ξ + s • perpUnit2 ξ ∈ interior K) ↦
      (interior_subset hs : t • ξ + s • perpUnit2 ξ ∈ K)
  have hU_bb : BddBelow U := hS_bb.mono hU_sub
  have hU_ba : BddAbove U := hS_ba.mono hU_sub
  have hU_conv : Convex ℝ U := fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    have hconv := hK.convex.interior hs₁ hs₂ ha hb hab
    have hcomb : a • (t • ξ + s₁ • perpUnit2 ξ) + b • (t • ξ + s₂ • perpUnit2 ξ) =
        t • ξ + (a * s₁ + b * s₂) • perpUnit2 ξ := by
      calc a • (t • ξ + s₁ • perpUnit2 ξ) + b • (t • ξ + s₂ • perpUnit2 ξ)
          = ((a + b) * t) • ξ + (a * s₁ + b * s₂) • perpUnit2 ξ := by module
        _ = t • ξ + (a * s₁ + b * s₂) • perpUnit2 ξ := by rw [hab, one_mul]
    change t • ξ + (a * s₁ + b * s₂) • perpUnit2 ξ ∈ interior K; rwa [← hcomb]
  have hU_Ioo : U = Ioo (sInf U) (sSup U) := by
    refine Subset.antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open s hs
      have h1 : s - r / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      have h2 : s + r / 2 ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      exact ⟨(csInf_le hU_bb h1).trans_lt (by linarith),
        (lt_add_of_pos_right s (half_pos hr)).trans_le (le_csSup hU_ba h2)⟩
    · obtain ⟨s₁, hs₁, hs₁_lt⟩ := exists_lt_of_csInf_lt ⟨s₀, hs₀⟩ hs.1
      obtain ⟨s₂, hs₂, hs₂_gt⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ hs.2
      exact hU_conv.ordConnected.out hs₁ hs₂ ⟨hs₁_lt.le, hs₂_gt.le⟩
  have hinf_lt_sup : sInf U < sSup U := by
    have hmem : s₀ ∈ Ioo (sInf U) (sSup U) := hU_Ioo ▸ hs₀; exact hmem.1.trans hmem.2
  have hS_eq : {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} = Icc (sInf U) (sSup U) := by
    rw [← closure_Ioo hinf_lt_sup.ne, ← hU_Ioo]
    refine Subset.antisymm (fun s hs ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      (hS_cl.closure_subset_iff.mpr hU_sub)
    have hdist : 0 < |s - s₀| + 1 := by positivity
    let θ : ℝ := min (1 / 2) (ε / (2 * (|s - s₀| + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    let s' : ℝ := (1 - θ) * s + θ * s₀
    have hs'_mem : s' ∈ U := by
      have hcomb : (1 - θ) • (t • ξ + s • perpUnit2 ξ) + θ • (t • ξ + s₀ • perpUnit2 ξ) =
          t • ξ + s' • perpUnit2 ξ := by dsimp [s']; module
      have hθ_lt1 : θ < 1 :=
        (min_le_left (1 / 2 : ℝ) (ε / (2 * (|s - s₀| + 1)))).trans_lt (by norm_num)
      have hmem_int := hK.convex.combo_closure_interior_mem_interior (subset_closure hs) hs₀
        (sub_pos.mpr hθ_lt1).le hθ_pos (by ring)
      change t • ξ + s' • perpUnit2 ξ ∈ interior K; rwa [← hcomb]
    refine ⟨s', hs'_mem, ?_⟩
    rw [Real.dist_eq, show s - s' = θ * (s - s₀) by dsimp [s']; ring, abs_mul, abs_of_pos hθ_pos]
    calc θ * |s - s₀| ≤ (ε / (2 * (|s - s₀| + 1))) * (|s - s₀| + 1) :=
          mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
            (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hdist.ne']
      _ < ε := half_lt_self hε
  exact ⟨hU_Ioo, hinf_lt_sup, hS_eq⟩

/-- For $t \in (\rho_-(\xi), \rho_+(\xi))$, `chordLeft K ξ t < chordRight K ξ t`. -/
theorem chordLeft_lt_chordRight {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    chordLeft K ξ t < chordRight K ξ t := by
  obtain ⟨_, hlt, hS⟩ := slice_interior_eq_Ioo hK hξ ht
  rw [chordLeft_apply, chordRight_apply, hS, csInf_Icc hlt.le, csSup_Icc hlt.le]; exact hlt

/-- For $t \in (\rho_-(\xi), \rho_+(\xi))$, the slice `{s | t • ξ + s • ξ⊥ ∈ K}` equals
`Icc (chordLeft K ξ t) (chordRight K ξ t)`. -/
theorem slice_eq_Icc_chordLeft_chordRight {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} = Icc (chordLeft K ξ t) (chordRight K ξ t) := by
  obtain ⟨_, hlt, hS⟩ := slice_interior_eq_Ioo hK hξ ht
  rw [chordLeft_apply, chordRight_apply, hS, csInf_Icc hlt.le, csSup_Icc hlt.le]

/-- For $t \in (\rho_-(\xi), \rho_+(\xi))$, the interior slice `{s | t • ξ + s • ξ⊥ ∈ interior K}`
equals `Ioo (chordLeft K ξ t) (chordRight K ξ t)`. -/
theorem slice_interior_eq_Ioo_chordLeft_chordRight {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ interior K} =
      Ioo (chordLeft K ξ t) (chordRight K ξ t) := by
  obtain ⟨hU, hlt, hS⟩ := slice_interior_eq_Ioo hK hξ ht
  rw [chordLeft_apply, chordRight_apply, hS, csInf_Icc hlt.le, csSup_Icc hlt.le]; exact hU

/-- For $t \in (\rho_-(\xi), \rho_+(\xi))$, the left chord endpoint lies on `frontier K`. -/
theorem add_chordLeft_smul_mem_frontier {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    t • ξ + chordLeft K ξ t • perpUnit2 ξ ∈ frontier K := by
  have hlt := chordLeft_lt_chordRight hK hξ ht
  refine ⟨subset_closure ?_, fun hnot ↦ ?_⟩
  · change chordLeft K ξ t ∈ {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K}
    rw [slice_eq_Icc_chordLeft_chordRight hK hξ ht]; exact left_mem_Icc.mpr hlt.le
  · change chordLeft K ξ t ∈ {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ interior K} at hnot
    rw [slice_interior_eq_Ioo_chordLeft_chordRight hK hξ ht] at hnot; exact lt_irrefl _ hnot.1

/-- For $t \in (\rho_-(\xi), \rho_+(\xi))$, the right chord endpoint lies on `frontier K`. -/
theorem add_chordRight_smul_mem_frontier {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    t • ξ + chordRight K ξ t • perpUnit2 ξ ∈ frontier K := by
  have hlt := chordLeft_lt_chordRight hK hξ ht
  refine ⟨subset_closure ?_, fun hnot ↦ ?_⟩
  · change chordRight K ξ t ∈ {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K}
    rw [slice_eq_Icc_chordLeft_chordRight hK hξ ht]; exact right_mem_Icc.mpr hlt.le
  · change chordRight K ξ t ∈ {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ interior K} at hnot
    rw [slice_interior_eq_Ioo_chordLeft_chordRight hK hξ ht] at hnot; exact lt_irrefl _ hnot.2

/-- On $(\rho_-(\xi), \rho_+(\xi))$,
`planarChordLength K ξ t = chordRight K ξ t - chordLeft K ξ t`. -/
theorem planarChordLength_eq_chordRight_sub_chordLeft {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    planarChordLength K ξ t = chordRight K ξ t - chordLeft K ξ t := by
  have hlt := chordLeft_lt_chordRight hK hξ ht
  rw [planarChordLength_apply, chordLength_apply,
    slice_eq_Icc_chordLeft_chordRight hK hξ ht, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]

/-- On $(\rho_-(\xi), \rho_+(\xi))$, `planarChordLength K ξ t` is strictly positive. -/
theorem planarChordLength_pos {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    0 < planarChordLength K ξ t := by
  rw [planarChordLength_eq_chordRight_sub_chordLeft hK hξ ht]
  exact sub_pos.mpr (chordLeft_lt_chordRight hK hξ ht)

private lemma slice_convex_combo_mem {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    (endpt : ℝ → ℝ)
    (hfr : ∀ {t}, t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ) → t • ξ + endpt t • perpUnit2 ξ ∈ frontier K)
    {t₁ t₂ a b : ℝ} (ht₁ : t₁ ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ))
    (ht₂ : t₂ ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * endpt t₁ + b * endpt t₂ ∈
      Icc (chordLeft K ξ (a * t₁ + b * t₂)) (chordRight K ξ (a * t₁ + b * t₂)) := by
  have hfr_sub : frontier K ⊆ K := fun _ hx ↦ hK.isClosed.closure_eq ▸ frontier_subset_closure hx
  have ht_comb : a * t₁ + b * t₂ ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ) :=
    (convex_Ioo _ _) ht₁ ht₂ ha hb hab
  have hconv := hK.convex (hfr_sub (hfr ht₁)) (hfr_sub (hfr ht₂)) ha hb hab
  have hcomb : a • (t₁ • ξ + endpt t₁ • perpUnit2 ξ) + b • (t₂ • ξ + endpt t₂ • perpUnit2 ξ) =
      (a * t₁ + b * t₂) • ξ + (a * endpt t₁ + b * endpt t₂) • perpUnit2 ξ := by module
  rw [hcomb] at hconv
  rwa [← slice_eq_Icc_chordLeft_chordRight hK hξ ht_comb]

/-- The left slice endpoint `chordLeft K ξ` is convex on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem convexOn_chordLeft {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ConvexOn ℝ (Ioo (rhoNeg K ξ) (rhoPos K ξ)) (chordLeft K ξ) :=
  ⟨convex_Ioo _ _, fun _ ht₁ _ ht₂ _ _ ha hb hab ↦
    (slice_convex_combo_mem hK hξ (chordLeft K ξ) (add_chordLeft_smul_mem_frontier hK hξ)
      ht₁ ht₂ ha hb hab).1⟩

/-- The right slice endpoint `chordRight K ξ` is concave on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem concaveOn_chordRight {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ConcaveOn ℝ (Ioo (rhoNeg K ξ) (rhoPos K ξ)) (chordRight K ξ) :=
  ⟨convex_Ioo _ _, fun _ ht₁ _ ht₂ _ _ ha hb hab ↦
    (slice_convex_combo_mem hK hξ (chordRight K ξ) (add_chordRight_smul_mem_frontier hK hξ)
      ht₁ ht₂ ha hb hab).2⟩

/-- Continuity of `chordLeft K ξ` on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem continuousOn_chordLeft {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ContinuousOn (chordLeft K ξ) (Ioo (rhoNeg K ξ) (rhoPos K ξ)) :=
  (convexOn_chordLeft hK hξ).continuousOn isOpen_Ioo

/-- Continuity of `chordRight K ξ` on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem continuousOn_chordRight {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ContinuousOn (chordRight K ξ) (Ioo (rhoNeg K ξ) (rhoPos K ξ)) := by
  have hconv : ConvexOn ℝ (Ioo (rhoNeg K ξ) (rhoPos K ξ)) (fun t ↦ -chordRight K ξ t) :=
    (concaveOn_chordRight hK hξ).neg
  simpa using (hconv.continuousOn isOpen_Ioo).neg

/-- Continuity of `planarChordLength K ξ` on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem continuousOn_planarChordLength {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ContinuousOn (planarChordLength K ξ) (Ioo (rhoNeg K ξ) (rhoPos K ξ)) := by
  refine ((continuousOn_chordRight hK hξ).sub (continuousOn_chordLeft hK hξ)).congr ?_
  exact fun _ ht ↦ planarChordLength_eq_chordRight_sub_chordLeft hK hξ ht

end ChordLength

/-! ### 3. Solid volume and Abel integral primitive (`\label{E:Abel}`) -/

section SolidVolume

/-- Positive-side area
$V_+(\xi, t) = \mathrm{vol}_2(K \cap \{x \mid t < \langle x, \xi \rangle\})$. -/
noncomputable def solidVolumePos (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  volume.real (K ∩ {x | t < ⟪x, ξ⟫_ℝ})

/-- Negative-side area
$V_-(\xi, t) = \mathrm{vol}_2(K \cap \{x \mid \langle x, \xi \rangle < t\})$. -/
noncomputable def solidVolumeNeg (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  volume.real (K ∩ {x | ⟪x, ξ⟫_ℝ < t})

/-- Function-level definitional equality for `solidVolumePos`. -/
theorem solidVolumePos_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    solidVolumePos K ξ = fun t ↦ volume.real (K ∩ {x | t < ⟪x, ξ⟫_ℝ}) := by rfl

/-- Pointwise definitional equality for `solidVolumePos`. -/
theorem solidVolumePos_apply (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solidVolumePos K ξ t = volume.real (K ∩ {x | t < ⟪x, ξ⟫_ℝ}) := by rfl

/-- Function-level definitional equality for `solidVolumeNeg`. -/
theorem solidVolumeNeg_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    solidVolumeNeg K ξ = fun t ↦ volume.real (K ∩ {x | ⟪x, ξ⟫_ℝ < t}) := by rfl

/-- Pointwise definitional equality for `solidVolumeNeg`. -/
theorem solidVolumeNeg_apply (K : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    solidVolumeNeg K ξ t = volume.real (K ∩ {x | ⟪x, ξ⟫_ℝ < t}) := by rfl

private lemma slice_integral_indicator_one {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (s : ℝ) :
    (∫ y : ↥(orthogonalHyperplane ξ),
      K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + y.1)) =
      planarChordLength K ξ s := by
  let e := (orthogonalHyperplaneEquivReal ξ hξ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (orthogonalHyperplaneEquivReal ξ hξ).measurePreserving
  rw [← hmp.integral_comp' (g := fun y : ↥(orthogonalHyperplane ξ) ↦
    K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + y.1))]
  let S : Set ℝ := {u : ℝ | s • ξ + u • perpUnit2 ξ ∈ K}
  have hS_closed : IsClosed S :=
    hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hind : (fun u : ℝ ↦ K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + (e u).1)) =
      S.indicator (1 : ℝ → ℝ) := by
    ext u
    have heu : (e u : EuclideanSpace ℝ (Fin 2)) = u • perpUnit2 ξ :=
      orthogonalHyperplaneEquivReal_apply ξ hξ u
    by_cases hu : u ∈ S
    · have hu' : s • ξ + u • perpUnit2 ξ ∈ K := hu; simp [S, heu, hu, hu']
    · have hu' : s • ξ + u • perpUnit2 ξ ∉ K := hu; simp [S, heu, hu, hu']
  change (∫ u : ℝ, K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + (e u).1)) =
    planarChordLength K ξ s
  rw [hind, integral_indicator_one hS_closed.measurableSet, planarChordLength_apply,
    chordLength_apply]

/-- For a convex body $K \subset \mathbb{R}^2$ and unit $\xi$, `planarChordLength K ξ` is
integrable on $\mathbb{R}$. -/
theorem integrable_planarChordLength {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    Integrable (planarChordLength K ξ) volume := by
  have hf : Integrable (K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    (integrableOn_const (hs := hK.volume_ne_top)).integrable_indicator hK.measurableSet
  exact (integrable_comp_orthogonalSlice_left ξ hξ hf).congr
    (Filter.Eventually.of_forall fun s ↦ slice_integral_indicator_one hK hξ s)

private lemma solidVolume_halfspace_integral {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    volume.real (K ∩ {x | ⟪x, ξ⟫_ℝ ∈ J}) = ∫ s in J, planarChordLength K ξ s := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := K ∩ {x | ⟪x, ξ⟫_ℝ ∈ J}
  have hA_meas : MeasurableSet A :=
    hK.measurableSet.inter (hJ.preimage (Continuous.measurable (by fun_prop)))
  have hA_fin : volume A ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hK.isCompact.measure_lt_top).ne
  have hf_int : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    (integrableOn_const (hs := hA_fin)).integrable_indicator hA_meas
  rw [← integral_indicator_one hA_meas, integral_comp_orthogonalSlice ξ hξ hf_int]
  have hslice : (fun s : ℝ ↦ ∫ y : ↥(orthogonalHyperplane ξ),
      A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + y.1)) =
      J.indicator (planarChordLength K ξ) := by
    ext s
    by_cases hs : s ∈ J
    · have hind : (fun y : ↥(orthogonalHyperplane ξ) ↦
          A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + y.1)) =
          fun y : ↥(orthogonalHyperplane ξ) ↦
            K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + y.1) := by
        ext y
        have hy : ⟪s • ξ + y.1, ξ⟫_ℝ = s := inner_smul_add_orthogonalHyperplane ξ hξ s y
        by_cases hyK : s • ξ + y.1 ∈ K
        · simp [A, hyK, hy, hs]
        · simp [A, hyK]
      rw [hind, slice_integral_indicator_one hK hξ s, Set.indicator_of_mem hs]
    · have hind : (fun y : ↥(orthogonalHyperplane ξ) ↦
          A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (s • ξ + y.1)) = fun _ ↦ (0 : ℝ) := by
        ext y
        have hy : ⟪s • ξ + y.1, ξ⟫_ℝ = s := inner_smul_add_orthogonalHyperplane ξ hξ s y
        exact Set.indicator_of_notMem
          (fun hmem ↦ hs (hy ▸ (hmem : s • ξ + y.1 ∈ K ∩ {x | ⟪x, ξ⟫_ℝ ∈ J}).2)) _
      rw [hind, integral_zero, Set.indicator_of_notMem hs]
  rw [hslice, integral_indicator hJ]

/-- The negative-side solid volume equals $\int_{(-\infty, t]} A_K(\xi, s)\,ds$. -/
theorem solidVolumeNeg_eq_integral {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    solidVolumeNeg K ξ t = ∫ s in Iic t, planarChordLength K ξ s := by
  rw [solidVolumeNeg_apply]
  exact (solidVolume_halfspace_integral hK hξ measurableSet_Iio).trans
    (setIntegral_congr_set Iio_ae_eq_Iic)

/-- The positive-side solid volume equals $\int_{[t, \infty)} A_K(\xi, s)\,ds$. -/
theorem solidVolumePos_eq_integral {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    solidVolumePos K ξ t = ∫ s in Ici t, planarChordLength K ξ s := by
  rw [solidVolumePos_apply]
  exact (solidVolume_halfspace_integral hK hξ measurableSet_Ioi).trans
    (setIntegral_congr_set Ioi_ae_eq_Ici)

/-- Sum identity $V_-(\xi, t) + V_+(\xi, t) = \mathrm{vol}_2(K)$. -/
theorem solidVolumeNeg_add_solidVolumePos {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    solidVolumeNeg K ξ t + solidVolumePos K ξ t = volume.real K := by
  have hint := integrable_planarChordLength hK hξ
  rw [solidVolumeNeg_eq_integral hK hξ t, solidVolumePos_eq_integral hK hξ t,
    ← setIntegral_congr_set Ioi_ae_eq_Ici,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    Iic_union_Ioi, setIntegral_univ]
  have hf : Integrable (K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    (integrableOn_const (hs := hK.volume_ne_top)).integrable_indicator hK.measurableSet
  rw [← integral_indicator_one hK.measurableSet, integral_comp_orthogonalSlice ξ hξ hf]
  congr 1 with s
  exact (slice_integral_indicator_one hK hξ s).symm

/-- Derivative of the negative-side area function:
$\frac{d}{dt} V_-(\xi, t) = A_K(\xi, t)$ on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem solidVolumeNeg_hasDerivAt {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    HasDerivAt (solidVolumeNeg K ξ) (planarChordLength K ξ t) t := by
  have hint := integrable_planarChordLength hK hξ
  have hcont : ContinuousAt (planarChordLength K ξ) t :=
    (continuousOn_planarChordLength hK hξ).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hd : HasDerivAt (fun u ↦ ∫ s in rhoNeg K ξ..u, planarChordLength K ξ s)
      (planarChordLength K ξ t) t :=
    intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
      hint.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [solidVolumeNeg_eq_integral hK hξ u]
  have hzero : ∫ s in Iic (rhoNeg K ξ), planarChordLength K ξ s = 0 := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      planarChordLength_eq_zero_of_lt_rhoNeg hK hξ hs
  have hunion : Iic u = Iic (rhoNeg K ξ) ∪ Ioc (rhoNeg K ξ) u := by
    ext s; simp only [mem_Iic, mem_union, mem_Ioc]
    exact ⟨fun hsu ↦ (le_or_gt s (rhoNeg K ξ)).elim Or.inl fun h ↦ Or.inr ⟨h, hsu⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans hu.1.le) (fun h2 ↦ h2.2)⟩
  rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hint.integrableOn hint.integrableOn, hzero, zero_add,
    intervalIntegral.integral_of_le hu.1.le]

/-- Derivative of the positive-side area function:
$\frac{d}{dt} V_+(\xi, t) = -A_K(\xi, t)$ on $(\rho_-(\xi), \rho_+(\xi))$. -/
theorem solidVolumePos_hasDerivAt {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)) :
    HasDerivAt (solidVolumePos K ξ) (-planarChordLength K ξ t) t := by
  have heq : solidVolumePos K ξ = fun u ↦ volume.real K - solidVolumeNeg K ξ u := by
    ext u; linarith [solidVolumeNeg_add_solidVolumePos hK hξ u]
  rw [heq]
  simpa [Pi.sub_def] using
    (hasDerivAt_const t (volume.real K)).sub (solidVolumeNeg_hasDerivAt hK hξ ht)

end SolidVolume

/-! ### 4. Smooth semi-algebraic boundary and radical-polynomial chords -/

section Hypotheses

/-- A set $K \subset \mathbb{R}^n$ has a smooth semi-algebraic boundary if $\partial K$ is
contained in the zero locus of an $\mathbb{R}$-polynomial $Q$ that is irreducible over
$\mathbb{C}$ and has nonvanishing gradient along $\partial K$. -/
def IsSmoothSemiAlgebraicBoundary {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ Q : MvPolynomial (Fin n) ℝ,
    Irreducible (MvPolynomial.map Complex.ofRealHom Q) ∧
      (∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0) ∧
      (∀ x ∈ frontier K, ∃ i : Fin n,
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)

/-- Definitional unfolding of `IsSmoothSemiAlgebraicBoundary`. -/
theorem isSmoothSemiAlgebraicBoundary_def {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsSmoothSemiAlgebraicBoundary K =
      (∃ Q : MvPolynomial (Fin n) ℝ,
        Irreducible (MvPolynomial.map Complex.ofRealHom Q) ∧
          (∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0) ∧
          (∀ x ∈ frontier K, ∃ i : Fin n,
            MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)) := by rfl

/-- Characterization of `IsSmoothSemiAlgebraicBoundary`. -/
@[simp]
theorem isSmoothSemiAlgebraicBoundary_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothSemiAlgebraicBoundary K ↔
      ∃ Q : MvPolynomial (Fin n) ℝ,
        Irreducible (MvPolynomial.map Complex.ofRealHom Q) ∧
          (∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0) ∧
          (∀ x ∈ frontier K, ∃ i : Fin n,
            MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0) :=
  Iff.rfl

private lemma pderiv_aeval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.aeval f P) =
      ∑ j : Fin n,
        MvPolynomial.aeval f (MvPolynomial.pderiv j P) * MvPolynomial.pderiv i (f j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | mul_X P k ih =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, ih,
      Pi.single_apply, mul_ite, mul_one, mul_zero, map_add, apply_ite (MvPolynomial.aeval f),
      map_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      mul_right_comm _ (f k), ← Finset.sum_mul]
    rw [Finset.sum_eq_single k (fun _ _ h ↦ ite_eq_right_iff.mpr fun hc ↦ (h hc.symm).elim)
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma eval_aeval_mv {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P k ih => simp [ih]

private lemma map_ofReal_aeval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval f P) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.map Complex.ofRealHom (f i))
        (MvPolynomial.map Complex.ofRealHom P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P k ih => simp [ih]

private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu ↦ hx.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [← e.symm_apply_apply x]; exact hu.map e.symm.toRingHom.toMonoidHom
  · have hmul : x = e.symm a * e.symm b := by rw [← map_mul, ← hab, e.symm_apply_apply]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left; rw [← e.apply_symm_apply a]; exact ha.map e.toRingHom.toMonoidHom
    · right; rw [← e.apply_symm_apply b]; exact hb.map e.toRingHom.toMonoidHom

private noncomputable def affineCoordPoly {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.C ((WithLp.ofLp (e 0)) i) +
    ∑ j : Fin n, MvPolynomial.C
      ((WithLp.ofLp (e.linearIsometryEquiv (EuclideanSpace.single j 1))) i) * MvPolynomial.X j

private lemma eval_affineCoordPoly {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval v (affineCoordPoly e i) = (WithLp.ofLp (e (WithLp.toLp 2 v))) i := by
  have hx_sum : WithLp.toLp 2 v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have he_x : e (WithLp.toLp 2 v) = e 0 + e.linearIsometryEquiv (WithLp.toLp 2 v) := by
    rw [add_comm (e 0), ← vadd_eq_add, ← e.map_vadd, vadd_eq_add, add_zero]
  rw [he_x, PiLp.add_apply]; conv_rhs => rw [hx_sum, map_sum]
  simp [affineCoordPoly, Finset.sum_apply, mul_comm]

/-- Affine isometries preserve `IsSmoothSemiAlgebraicBoundary`. -/
theorem IsSmoothSemiAlgebraicBoundary.affineIsometryEquiv_image {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSmoothSemiAlgebraicBoundary K)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsSmoothSemiAlgebraicBoundary (e '' K) := by
  obtain ⟨Q, hQ_irr, hQ_zero, hQ_grad⟩ := hK
  let f := affineCoordPoly e.symm
  let g := affineCoordPoly e
  let Φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := MvPolynomial.aeval f
  let Ψ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := MvPolynomial.aeval g
  have hΨΦ : ∀ P, Ψ (Φ P) = P := fun P ↦ MvPolynomial.funext fun v ↦ by
    rw [eval_aeval_mv, eval_aeval_mv]
    rw [show (fun i ↦ MvPolynomial.eval (fun j ↦ MvPolynomial.eval v (g j)) (f i)) = v from
      funext fun i ↦ by simp only [g, f, eval_affineCoordPoly]; simp]
  have hΦΨ : ∀ P, Φ (Ψ P) = P := fun P ↦ MvPolynomial.funext fun v ↦ by
    rw [eval_aeval_mv, eval_aeval_mv]
    rw [show (fun j ↦ MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (f i)) (g j)) = v from
      funext fun j ↦ by simp only [f, g, eval_affineCoordPoly]; simp]
  let ΦC : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.map Complex.ofRealHom (f i))
  let ΨC : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun j ↦ MvPolynomial.map Complex.ofRealHom (g j))
  have hΨCΦC : ∀ P, ΨC (ΦC P) = P := fun P ↦ AlgHom.congr_fun
    (MvPolynomial.algHom_ext (f := ΨC.comp ΦC) (g := AlgHom.id ℂ _) fun i ↦ by
      have hf : Ψ (f i) = MvPolynomial.X i := by simpa [Φ] using hΨΦ (MvPolynomial.X i)
      dsimp [ΦC, ΨC]
      rw [MvPolynomial.aeval_X, ← map_ofReal_aeval g (f i), hf, MvPolynomial.map_X]) P
  have hΦCΨC : ∀ P, ΦC (ΨC P) = P := fun P ↦ AlgHom.congr_fun
    (MvPolynomial.algHom_ext (f := ΦC.comp ΨC) (g := AlgHom.id ℂ _) fun j ↦ by
      have hg : Φ (g j) = MvPolynomial.X j := by simpa [Ψ] using hΦΨ (MvPolynomial.X j)
      dsimp [ΦC, ΨC]
      rw [MvPolynomial.aeval_X, ← map_ofReal_aeval f (g j), hg, MvPolynomial.map_X]) P
  let eC : MvPolynomial (Fin n) ℂ ≃+* MvPolynomial (Fin n) ℂ :=
    { toFun := ΦC, invFun := ΨC, left_inv := hΨCΦC, right_inv := hΦCΨC,
      map_mul' := ΦC.map_mul, map_add' := ΦC.map_add }
  have himg_fr : frontier (e '' K) = e '' frontier K :=
    (e.toContinuousAffineEquiv.toHomeomorph.image_frontier K).symm
  refine ⟨Φ Q, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [map_ofReal_aeval f Q]; exact irreducible_of_ringEquiv eC hQ_irr
  · rw [himg_fr] at hy; rcases hy with ⟨x, hx, rfl⟩
    rw [eval_aeval_mv, show (fun i ↦ MvPolynomial.eval (WithLp.ofLp (e x)) (f i)) =
      WithLp.ofLp x from funext fun i ↦ by simp only [f, eval_affineCoordPoly]; simp]
    exact hQ_zero x hx
  · rw [himg_fr] at hy; rcases hy with ⟨x, hx, rfl⟩
    by_contra hzero; push Not at hzero
    obtain ⟨k, hk⟩ := hQ_grad x hx; apply hk
    conv_lhs => rw [(hΨΦ Q).symm]
    dsimp [Ψ]; rw [pderiv_aeval, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, eval_aeval_mv,
      show (fun j ↦ MvPolynomial.eval (WithLp.ofLp x) (g j)) = WithLp.ofLp (e x) from
        funext fun j ↦ by simp only [g, eval_affineCoordPoly],
      hzero i, zero_mul]

/-- A set $K \subset \mathbb{R}^n$ has radical-polynomial chords of order $m$ if $m > 0$ and
along any family of parallel lines near a line meeting $\mathrm{int}(K)$, the $m$-th power of the
chord length is locally a polynomial in the shift parameter $t$. -/
def HasRadicalPolynomialChords {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Prop :=
  0 < m ∧
    ∀ (p₀ v ξ : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 → ‖ξ‖ = 1 →
      (∃ s : ℝ, p₀ + s • v ∈ interior K) →
      ∃ δ > 0, ∃ P : ℝ[X], ∀ t : ℝ, |t| < δ → chordLength K (p₀ + t • ξ) v ^ m = P.eval t

/-- Definitional unfolding of `HasRadicalPolynomialChords`. -/
theorem hasRadicalPolynomialChords_def {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HasRadicalPolynomialChords K m =
      (0 < m ∧
        ∀ (p₀ v ξ : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 → ‖ξ‖ = 1 →
          (∃ s : ℝ, p₀ + s • v ∈ interior K) →
          ∃ δ > 0, ∃ P : ℝ[X], ∀ t : ℝ, |t| < δ →
            chordLength K (p₀ + t • ξ) v ^ m = P.eval t) := by rfl

/-- Characterization of `HasRadicalPolynomialChords`. -/
@[simp]
theorem hasRadicalPolynomialChords_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} :
    HasRadicalPolynomialChords K m ↔
      0 < m ∧
        ∀ (p₀ v ξ : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 → ‖ξ‖ = 1 →
          (∃ s : ℝ, p₀ + s • v ∈ interior K) →
          ∃ δ > 0, ∃ P : ℝ[X], ∀ t : ℝ, |t| < δ →
            chordLength K (p₀ + t • ξ) v ^ m = P.eval t :=
  Iff.rfl

/-- Affine isometries preserve `HasRadicalPolynomialChords`. -/
theorem HasRadicalPolynomialChords.affineIsometryEquiv_image {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} (hK : HasRadicalPolynomialChords K m)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasRadicalPolynomialChords (e '' K) m := by
  refine ⟨hK.1, fun p₀ v ξ hv hξ ⟨s, hs⟩ ↦ ?_⟩
  let L := e.linearIsometryEquiv
  have hL : ∀ w, e.symm.linearIsometryEquiv w = L.symm w := fun w ↦ by
    apply L.injective
    have h1 : e (e.symm.linearIsometryEquiv w +ᵥ e.symm 0) =
        L (e.symm.linearIsometryEquiv w) +ᵥ e (e.symm 0) :=
      e.map_vadd (e.symm 0) (e.symm.linearIsometryEquiv w)
    rw [← e.symm.map_vadd, vadd_eq_add, add_zero, e.apply_symm_apply,
      e.apply_symm_apply, vadd_eq_add, add_zero] at h1
    rw [← h1, L.apply_symm_apply]
  have hv' : ‖L.symm v‖ = 1 := by simp [L, hv]
  have hξ' : ‖L.symm ξ‖ = 1 := by simp [L, hξ]
  have hs' : e.symm p₀ + s • L.symm v ∈ interior K := by
    have himg : interior (e '' K) = e '' interior K :=
      (e.toContinuousAffineEquiv.toHomeomorph.image_interior K).symm
    rw [himg] at hs; rcases hs with ⟨x, hx, hxe⟩
    have hmap : e.symm (p₀ + s • v) = e.symm p₀ + s • L.symm v := by
      rw [add_comm p₀ (s • v), ← vadd_eq_add, e.symm.map_vadd, vadd_eq_add, map_smul, add_comm,
        hL v]
    rwa [← hmap, ← hxe, e.symm_apply_apply]
  obtain ⟨δ, hδ, P, hP⟩ := hK.2 (e.symm p₀) (L.symm v) (L.symm ξ) hv' hξ' ⟨s, hs'⟩
  refine ⟨δ, hδ, P, fun t ht ↦ ?_⟩
  have he_base : e (e.symm p₀ + t • L.symm ξ) = p₀ + t • ξ := by
    rw [add_comm (e.symm p₀) _, ← vadd_eq_add, e.map_vadd, vadd_eq_add, map_smul,
      e.apply_symm_apply, add_comm]
    change p₀ + t • L (L.symm ξ) = p₀ + t • ξ; rw [L.apply_symm_apply]
  have hlen := chordLength_affineIsometryEquiv_image K e (e.symm p₀ + t • L.symm ξ) (L.symm v)
  rw [he_base, show e.linearIsometryEquiv (L.symm v) = v from L.apply_symm_apply v] at hlen
  rw [hlen]; exact hP t ht

/-- Small-`t` to global `(rhoNeg K ξ, rhoPos K ξ)` gluing in dimension 2:
under `HasRadicalPolynomialChords K m`, `planarChordLength K ξ t ^ m` is given by a single nonzero
polynomial across the entire open slice interval `(rhoNeg K ξ, rhoPos K ξ)`. -/
theorem HasRadicalPolynomialChords.exists_poly_planarChordLength_Ioo
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    (hK : Convex.IsConvexBody K) (hRad : HasRadicalPolynomialChords K m)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ∃ P : ℝ[X], P ≠ 0 ∧ ∀ t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ),
      planarChordLength K ξ t ^ m = P.eval t := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hlt : rhoNeg K ξ < rhoPos K ξ := rhoNeg_lt_rhoPos hK hξ_ne
  let I : Set ℝ := Ioo (rhoNeg K ξ) (rhoPos K ξ)
  have hlocal : ∀ s₀ ∈ I, ∃ δ > 0, ∃ Q : ℝ[X], ∀ t ∈ Metric.ball s₀ δ,
      planarChordLength K ξ t ^ m = Q.eval t := fun s₀ hs₀ ↦ by
    obtain ⟨x₀, hx₀_int, hx₀_eq⟩ := exists_mem_interior_inner_eq hK hξ_ne hs₀
    have hs_mem : ∃ s : ℝ, s₀ • ξ + s • perpUnit2 ξ ∈ interior K := by
      refine ⟨⟪x₀, perpUnit2 ξ⟫_ℝ, ?_⟩
      have hx₀_dec := eq_inner_smul_add_perpUnit2 hξ x₀
      rw [hx₀_eq] at hx₀_dec; simpa [← hx₀_dec] using hx₀_int
    obtain ⟨δ, hδ, P₀, hP₀⟩ := hRad.2 (s₀ • ξ) (perpUnit2 ξ) ξ (by simp [hξ]) hξ hs_mem
    refine ⟨δ, hδ, P₀.comp (Polynomial.X - Polynomial.C s₀), fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hval := hP₀ (t - s₀) ht
    rw [show s₀ • ξ + (t - s₀) • ξ = t • ξ by module] at hval
    rw [planarChordLength_apply, hval, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  let t₀ : ℝ := (rhoNeg K ξ + rhoPos K ξ) / 2
  have ht₀ : t₀ ∈ I := ⟨by dsimp [t₀]; linarith [hlt], by dsimp [t₀]; linarith [hlt]⟩
  obtain ⟨δ₀, hδ₀, P, hP⟩ := hlocal t₀ ht₀
  let U : Set ℝ := {t ∈ I | ∃ ε > 0, ∀ t' ∈ Metric.ball t ε ∩ I,
    planarChordLength K ξ t' ^ m = P.eval t'}
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun t ⟨htI, ε, hε, hPε⟩ ↦ by
    obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t htI
    refine ⟨min ε r, lt_min hε hr, fun t' ht' ↦ ?_⟩
    have ht'_I : t' ∈ I := hr_ball ((Metric.ball_subset_ball (min_le_right _ _)) ht')
    have hε' : 0 < ε - dist t' t := by
      have := Metric.mem_ball.mp ht'; linarith [min_le_left ε r]
    refine ⟨ht'_I, ε - dist t' t, hε', fun s ⟨hs1, hs2⟩ ↦ hPε s ⟨?_, hs2⟩⟩
    rw [Metric.mem_ball] at hs1 ht' ⊢; linarith [dist_triangle s t' t, min_le_left ε r]
  have hV_open : IsOpen (I \ U) := Metric.isOpen_iff.mpr fun t ⟨htI, htU⟩ ↦ by
    obtain ⟨δ, hδ, Q, hQ⟩ := hlocal t htI
    obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t htI
    refine ⟨min δ r, lt_min hδ hr, fun t' ht' ↦ ?_⟩
    have ht'_I : t' ∈ I := hr_ball ((Metric.ball_subset_ball (min_le_right _ _)) ht')
    refine ⟨ht'_I, fun ⟨_, ε, hε, hPε⟩ ↦ htU ?_⟩
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter (Metric.isOpen_ball.inter isOpen_Ioo)) t'
      ⟨Metric.ball_subset_ball (min_le_left _ _) ht', Metric.mem_ball_self hε, ht'_I⟩
    have hPQ_inf : Set.Infinite {s : ℝ | P.eval s = Q.eval s} := by
      refine (Set.Ioo_infinite (a := t') (b := t' + ρ) (by linarith)).mono fun s hs ↦ ?_
      have hsW := hρ_ball (show s ∈ Metric.ball t' ρ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact (hPε s hsW.2).symm.trans (hQ s hsW.1)
    exact ⟨htI, δ, hδ, fun s hs ↦ Polynomial.eq_of_infinite_eval_eq P Q hPQ_inf ▸ hQ s hs.1⟩
  have hU_sub : I ⊆ U := isPreconnected_Ioo.subset_left_of_subset_union hU_open hV_open
    (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
    (fun s hs ↦ by by_cases hsu : s ∈ U <;> [exact Or.inl hsu; exact Or.inr ⟨hs, hsu⟩])
    ⟨t₀, ht₀, ht₀, δ₀, hδ₀, fun s hs ↦ hP s hs.1⟩
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    have hev := hP t₀ (Metric.mem_ball_self hδ₀); rw [hP0, Polynomial.eval_zero] at hev
    exact (pow_pos (planarChordLength_pos hK hξ ht₀) m).ne' hev
  exact ⟨P, hP_ne, fun t ht ↦ (hU_sub ht).2.choose_spec.2 t
    ⟨Metric.mem_ball_self (hU_sub ht).2.choose_spec.1, ht⟩⟩

end Hypotheses

/-! ### 5. Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive witness: the closed unit disk in $\mathbb{R}^2$ is a convex body. -/
theorem isConvexBody_closedBall_zero_one_two :
    Convex.IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one

private noncomputable def mvToPolyPolyℂ : MvPolynomial (Fin 2) ℂ →+* (ℂ[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X]

private noncomputable def polyPolyToMvℂ : (ℂ[X])[X] →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
    (MvPolynomial.X 0)

private lemma polyPolyToMvℂ_mvToPolyPolyℂ (Q : MvPolynomial (Fin 2) ℂ) :
    polyPolyToMvℂ (mvToPolyPolyℂ Q) = Q := by
  have hcomp : polyPolyToMvℂ.comp mvToPolyPolyℂ = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a ↦ by simp [mvToPolyPolyℂ, polyPolyToMvℂ])
      fun i ↦ by fin_cases i <;> simp [mvToPolyPolyℂ, polyPolyToMvℂ]
  exact RingHom.congr_fun hcomp Q

private lemma mvToPolyPolyℂ_polyPolyToMvℂ (P : (ℂ[X])[X]) :
    mvToPolyPolyℂ (polyPolyToMvℂ P) = P := by
  have hcomp : mvToPolyPolyℂ.comp polyPolyToMvℂ = RingHom.id (ℂ[X])[X] := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) (by simp [mvToPolyPolyℂ, polyPolyToMvℂ])
    have hinner : ((mvToPolyPolyℂ.comp polyPolyToMvℂ).comp Polynomial.C : ℂ[X] →+* (ℂ[X])[X]) =
        Polynomial.C :=
      Polynomial.ringHom_ext (fun a ↦ by simp [mvToPolyPolyℂ, polyPolyToMvℂ])
        (by simp [mvToPolyPolyℂ, polyPolyToMvℂ])
    exact RingHom.congr_fun hinner r
  exact RingHom.congr_fun hcomp P

private lemma irreducible_circle_mvPolynomial :
    Irreducible (MvPolynomial.map Complex.ofRealHom
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)) := by
  let e : MvPolynomial (Fin 2) ℂ ≃+* (ℂ[X])[X] :=
    { toFun := mvToPolyPolyℂ, invFun := polyPolyToMvℂ,
      left_inv := polyPolyToMvℂ_mvToPolyPolyℂ, right_inv := mvToPolyPolyℂ_polyPolyToMvℂ,
      map_mul' := mvToPolyPolyℂ.map_mul, map_add' := mvToPolyPolyℂ.map_add }
  set P : (ℂ[X])[X] := (Polynomial.X : (ℂ[X])[X]) ^ 2 +
    Polynomial.C ((Polynomial.X : ℂ[X]) ^ 2 - 1)
  have heq : e (MvPolynomial.map Complex.ofRealHom
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)) = P := by
    rw [map_sub, map_add, map_pow, map_pow, map_one, MvPolynomial.map_X, MvPolynomial.map_X]
    change mvToPolyPolyℂ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = P
    rw [map_sub, map_add, map_pow, map_pow, map_one]
    dsimp [mvToPolyPolyℂ, P]
    rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]; simp; ring
  suffices hirr : Irreducible P by
    have hsym : e.symm P = MvPolynomial.map Complex.ofRealHom
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) := by
      rw [← heq, e.symm_apply_apply]
    exact hsym ▸ irreducible_of_ringEquiv e.symm hirr
  have hP_monic : P.Monic := by dsimp [P]; monicity!
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hP_monic.leadingCoeff]
  have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
  have hBu : IsUnit B.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm, hlc]⟩
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (fun h ↦ by simp [h] at hlc) (fun h ↦ by simp [h] at hlc),
      ← hAB, hP_deg]
  by_cases hdA : A.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hdA]
    exact Polynomial.isUnit_C.mpr (by rwa [Polynomial.leadingCoeff, hdA] at hAu)
  · by_cases hdB : B.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hdB]
      exact Polynomial.isUnit_C.mpr (by rwa [Polynomial.leadingCoeff, hdB] at hBu)
    · exfalso
      have hdA1 : A.natDegree = 1 := by omega
      obtain ⟨u, hu⟩ := hAu
      let r : ℂ[X] := -((u⁻¹ : (ℂ[X])ˣ) : ℂ[X]) * A.coeff 0
      have hA_root : A.eval r = 0 := by
        have hA1 : A.coeff 1 = A.leadingCoeff := by rw [← hdA1, Polynomial.leadingCoeff]
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdA1.le, hA1, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, ← hu]
        dsimp [r]; rw [← mul_assoc, mul_neg, Units.mul_inv, neg_mul, one_mul, neg_add_cancel]
      have hP_root : P.eval r = 0 := by rw [hAB, Polynomial.eval_mul, hA_root, zero_mul]
      have hr_sq : r ^ 2 = 1 - (Polynomial.X : ℂ[X]) ^ 2 := by
        dsimp [P] at hP_root
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          at hP_root
        linear_combination hP_root
      have hr0 : r ≠ 0 := fun hr_zero ↦ by
        have h0 := congrArg (Polynomial.eval (0 : ℂ)) hr_sq; rw [hr_zero] at h0; norm_num at h0
      have hr_deg : r.natDegree = 1 := by
        have h2 : 2 * r.natDegree = (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree := by
          rw [← Polynomial.natDegree_pow', hr_sq]
          intro hlc0; exact hr0 (Polynomial.leadingCoeff_eq_zero.mp (by
            simpa [Polynomial.leadingCoeff_pow] using hlc0))
        have hdeg_rhs : (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree = 2 := by compute_degree!
        omega
      have hr_ev : ∀ z : ℂ, z = 1 ∨ z = -1 → r.eval z = 0 := fun z hz ↦ sq_eq_zero_iff.mp (by
        have h := congrArg (Polynomial.eval z) hr_sq
        rcases hz with rfl | rfl <;> simpa [Polynomial.eval_pow] using h)
      have hcard : ({(1 : ℂ), -1} : Finset ℂ).card ≤ r.roots.card :=
        (Finset.card_le_card fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0]; exact hr_ev z hz).trans
          r.roots.toFinset_card_le
      rw [Finset.card_pair (by norm_num)] at hcard
      have := hcard.trans (Polynomial.card_roots' r); omega

/-- Positive witness: the closed unit disk in $\mathbb{R}^2$ has a smooth semi-algebraic
boundary (with defining polynomial $Q(x_0, x_1) = x_0^2 + x_1^2 - 1$). -/
theorem isSmoothSemiAlgebraicBoundary_closedBall_zero_one_two :
    IsSmoothSemiAlgebraicBoundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hsq_of : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := fun x hx ↦ by
    rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hx
    have := congrArg (· ^ 2) hx; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hp : ∀ i : Fin 2, MvPolynomial.pderiv i
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
      2 * MvPolynomial.X i := fun i ↦ by
    fin_cases i <;>
      · rw [pow_two, pow_two]; simp [map_sub, map_add, MvPolynomial.pderiv_X]; ring
  refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1, irreducible_circle_mvPolynomial,
    fun x hx ↦ by simp [map_sub, map_add, map_pow, MvPolynomial.eval_X, hsq_of x hx],
    fun x hx ↦ ?_⟩
  have hsq := hsq_of x hx
  by_cases hx0 : x.ofLp 0 = 0
  · refine ⟨1, ?_⟩
    have hx1 : x.ofLp 1 ≠ 0 := fun h1 ↦ by rw [hx0, h1] at hsq; norm_num at hsq
    rw [hp 1]; simp [hx1]
  · exact ⟨0, by rw [hp 0]; simp [hx0]⟩

private lemma chordLength_closedBall_zero_one_sq {n : ℕ}
    (p v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (hdisc : 0 ≤ 1 - ‖p‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) :
    chordLength (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) p v ^ 2 =
      4 * (1 - ‖p‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) := by
  let Δ : ℝ := 1 - ‖p‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2
  have hset : {s : ℝ | p + s • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} =
      Icc (-⟪p, v⟫_ℝ - Real.sqrt Δ) (-⟪p, v⟫_ℝ + Real.sqrt Δ) := by
    ext s; rw [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, mem_Icc]
    have hnorm_sq : ‖p + s • v‖ ^ 2 = (s + ⟪p, v⟫_ℝ) ^ 2 + (‖p‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2) := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    constructor
    · intro hle
      have habs : |s + ⟪p, v⟫_ℝ| ≤ Real.sqrt Δ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (p + s • v), hnorm_sq])
      rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      have habs : |s + ⟪p, v⟫_ℝ| ≤ Real.sqrt Δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsub : (s + ⟪p, v⟫_ℝ) ^ 2 ≤ Δ := by
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg Δ, abs_nonneg (s + ⟪p, v⟫_ℝ)]) habs
        rwa [sq_abs, Real.sq_sqrt hdisc] at this
      have hsq : ‖p + s • v‖ ^ 2 ≤ 1 := by rw [hnorm_sq]; linarith
      nlinarith [norm_nonneg (p + s • v)]
  rw [chordLength_apply, hset, Measure.real_def, Real.volume_Icc,
    show (-⟪p, v⟫_ℝ + Real.sqrt Δ) - (-⟪p, v⟫_ℝ - Real.sqrt Δ) = 2 * Real.sqrt Δ by ring,
    ENNReal.toReal_ofReal (by positivity), mul_pow, Real.sq_sqrt hdisc]; norm_num

/-- Positive witness: the closed unit disk in $\mathbb{R}^2$ satisfies
`HasRadicalPolynomialChords ... 2`. -/
theorem hasRadicalPolynomialChords_closedBall_zero_one_two :
    HasRadicalPolynomialChords (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 := by
  refine ⟨by norm_num, fun p₀ v ξ hv hξ ⟨s₀, hs₀⟩ ↦ ?_⟩
  rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_ball,
    dist_zero_right] at hs₀
  have hnorm_sq₀ : ‖p₀ + s₀ • v‖ ^ 2 =
      (s₀ + ⟪p₀, v⟫_ℝ) ^ 2 + (‖p₀‖ ^ 2 - ⟪p₀, v⟫_ℝ ^ 2) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hΔ₀ : 0 < 1 - ‖p₀‖ ^ 2 + ⟪p₀, v⟫_ℝ ^ 2 := by
    nlinarith [norm_nonneg (p₀ + s₀ • v), sq_nonneg (s₀ + ⟪p₀, v⟫_ℝ), hnorm_sq₀]
  let c₀ : ℝ := 4 * (1 - ‖p₀‖ ^ 2 + ⟪p₀, v⟫_ℝ ^ 2)
  let c₁ : ℝ := 4 * (2 * ⟪p₀, v⟫_ℝ * ⟪ξ, v⟫_ℝ - 2 * ⟪p₀, ξ⟫_ℝ)
  let c₂ : ℝ := 4 * (⟪ξ, v⟫_ℝ ^ 2 - 1)
  let P : ℝ[X] := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X ^ 2
  have hP_eval : ∀ t : ℝ,
      P.eval t = 4 * (1 - ‖p₀ + t • ξ‖ ^ 2 + ⟪p₀ + t • ξ, v⟫_ℝ ^ 2) := fun t ↦ by
    have hn : ‖p₀ + t • ξ‖ ^ 2 = ‖p₀‖ ^ 2 + 2 * ⟪p₀, ξ⟫_ℝ * t + t ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hξ, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hi : ⟪p₀ + t • ξ, v⟫_ℝ = ⟪p₀, v⟫_ℝ + t * ⟪ξ, v⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [hn, hi]; dsimp [P, c₀, c₁, c₂]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]; ring
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  let δ : ℝ := min 1 (c₀ / (2 * (|c₁| + |c₂| + 1)))
  refine ⟨δ, lt_min zero_lt_one (by positivity), P, fun t ht ↦ ?_⟩
  have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
  have ht_sq : t ^ 2 ≤ |t| := by
    nlinarith [abs_nonneg t, (abs_lt.mp ht1).1, (abs_lt.mp ht1).2, le_abs_self t, neg_le_abs t]
  have hbound : |c₁ * t + c₂ * t ^ 2| ≤ c₀ / 2 := by
    have h1 : |c₁ * t + c₂ * t ^ 2| ≤ (|c₁| + |c₂| + 1) * |t| := by
      calc |c₁ * t + c₂ * t ^ 2| ≤ |c₁ * t| + |c₂ * t ^ 2| := abs_add_le _ _
        _ = |c₁| * |t| + |c₂| * t ^ 2 := by rw [abs_mul c₁ t, abs_mul c₂ (t ^ 2), abs_sq]
        _ ≤ |c₁| * |t| + |c₂| * |t| := by gcongr
        _ ≤ (|c₁| + |c₂| + 1) * |t| := by nlinarith [abs_nonneg t]
    have h2 : |t| ≤ c₀ / (2 * (|c₁| + |c₂| + 1)) := ht.le.trans (min_le_right _ _)
    exact h1.trans (calc (|c₁| + |c₂| + 1) * |t|
        ≤ (|c₁| + |c₂| + 1) * (c₀ / (2 * (|c₁| + |c₂| + 1))) := by gcongr
      _ = c₀ / 2 := by field_simp)
  have hPt_pos : 0 < P.eval t := by
    have hval : P.eval t = c₀ + (c₁ * t + c₂ * t ^ 2) := by
      dsimp [P]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]; ring
    rw [hval]; linarith [(abs_le.mp hbound).1]
  have hdisc : 0 ≤ 1 - ‖p₀ + t • ξ‖ ^ 2 + ⟪p₀ + t • ξ, v⟫_ℝ ^ 2 := by
    rw [hP_eval t] at hPt_pos; linarith
  rw [chordLength_closedBall_zero_one_sq (p₀ + t • ξ) v hv hdisc, hP_eval t]

/-- Combined positive witness verifying that the closed unit disk in $\mathbb{R}^2$ satisfies
all hypotheses of `IsConvexBody`, `IsSmoothSemiAlgebraicBoundary`, and
`HasRadicalPolynomialChords ... 2`. -/
theorem closedBall_zero_one_witness :
    Convex.IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsSmoothSemiAlgebraicBoundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      HasRadicalPolynomialChords (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 :=
  ⟨isConvexBody_closedBall_zero_one_two, isSmoothSemiAlgebraicBoundary_closedBall_zero_one_two,
    hasRadicalPolynomialChords_closedBall_zero_one_two⟩

private lemma unitSquare_edge_mem_frontier {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (hxy : x = 1 ∨ y = 1) :
    WithLp.toLp 2 ![x, y] ∈
      frontier (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hmem : WithLp.toLp 2 ![x, y] ∈
      (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, ConvexBody.mem_unitSquareEuclideanFinTwo]; exact ⟨hx, hy⟩
  refine ⟨subset_closure hmem, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  rcases hxy with rfl | rfl
  · have hmem' : WithLp.toLp 2 ![1, y] + (r / 2) • EuclideanSpace.single (0 : Fin 2) 1 ∈
        (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
      interior_subset (hball (by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
          PiLp.norm_single, norm_one, mul_one]; linarith))
    rw [SetLike.mem_coe, ConvexBody.mem_unitSquareEuclideanFinTwo] at hmem'
    have h0 := hmem'.1.2; simp at h0; linarith
  · have hmem' : WithLp.toLp 2 ![x, 1] + (r / 2) • EuclideanSpace.single (1 : Fin 2) 1 ∈
        (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
      interior_subset (hball (by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
          PiLp.norm_single, norm_one, mul_one]; linarith))
    rw [SetLike.mem_coe, ConvexBody.mem_unitSquareEuclideanFinTwo] at hmem'
    have h1 := hmem'.2.2; simp at h1; linarith

private lemma eval_aeval_poly (f : Fin 2 → ℝ[X]) (Q : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (MvPolynomial.aeval f Q).eval t = MvPolynomial.eval (fun i ↦ (f i).eval t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P i ih => simp [ih]

private lemma derivative_aeval_poly (f : Fin 2 → ℝ[X]) (Q : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval f Q).derivative =
      ∑ i : Fin 2, MvPolynomial.aeval f (MvPolynomial.pderiv i Q) * (f i).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | mul_X P k ih =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, ih, Pi.single_apply, mul_ite, mul_one, mul_zero, map_add,
      apply_ite (MvPolynomial.aeval f), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, mul_right_comm _ (f k), ← Finset.sum_mul]
    rw [Finset.sum_eq_single k (fun _ _ h ↦ ite_eq_right_iff.mpr fun hc ↦ (h hc.symm).elim)
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Negative witness: the unit square $[-1, 1]^2$ in $\mathbb{R}^2$ does NOT satisfy
`IsSmoothSemiAlgebraicBoundary`, because any polynomial vanishing on both edges $x_0 = 1$ and
$x_1 = 1$ has vanishing gradient at the corner $(1, 1)$. -/
theorem not_isSmoothSemiAlgebraicBoundary_unitSquareEuclideanFinTwo :
    ¬ IsSmoothSemiAlgebraicBoundary
      (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨Q, _, hQ_zero, hQ_grad⟩
  let f₀ : Fin 2 → ℝ[X] := ![1, Polynomial.X]
  let f₁ : Fin 2 → ℝ[X] := ![Polynomial.X, 1]
  have hf₀ : MvPolynomial.aeval f₀ Q = 0 := Polynomial.eq_of_infinite_eval_eq _ 0
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun y hy ↦ by
      have hz := hQ_zero _
        (unitSquare_edge_mem_frontier ⟨by norm_num, by norm_num⟩ hy (Or.inl rfl))
      have hvec : (fun i ↦ (f₀ i).eval y) = ![1, y] := by ext i; fin_cases i <;> simp [f₀]
      simp only [mem_ofPred_eq, Polynomial.eval_zero]; rw [eval_aeval_poly, hvec]; simpa using hz)
  have hf₁ : MvPolynomial.aeval f₁ Q = 0 := Polynomial.eq_of_infinite_eval_eq _ 0
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ by
      have hz := hQ_zero _
        (unitSquare_edge_mem_frontier hx ⟨by norm_num, by norm_num⟩ (Or.inr rfl))
      have hvec : (fun i ↦ (f₁ i).eval x) = ![x, 1] := by ext i; fin_cases i <;> simp [f₁]
      simp only [mem_ofPred_eq, Polynomial.eval_zero]; rw [eval_aeval_poly, hvec]; simpa using hz)
  obtain ⟨i, hi⟩ := hQ_grad _ (unitSquare_edge_mem_frontier (x := 1) (y := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (Or.inl rfl))
  fin_cases i <;> apply hi
  · have hder : (MvPolynomial.aeval f₁ Q).derivative = 0 := by
      rw [hf₁, Polynomial.derivative_zero]
    rw [derivative_aeval_poly, Fin.sum_univ_two] at hder
    simp only [f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_one, mul_zero, add_zero] at hder
    have h0 := congrArg (Polynomial.eval (1 : ℝ)) hder
    have hvec : (fun j ↦ (f₁ j).eval 1) = ![1, 1] := by ext j; fin_cases j <;> simp [f₁]
    rw [eval_aeval_poly, hvec, Polynomial.eval_zero] at h0; simpa using h0
  · have hder : (MvPolynomial.aeval f₀ Q).derivative = 0 := by
      rw [hf₀, Polynomial.derivative_zero]
    rw [derivative_aeval_poly, Fin.sum_univ_two] at hder
    simp only [f₀, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.derivative_one, mul_zero,
      Polynomial.derivative_X, mul_one, zero_add] at hder
    have h0 := congrArg (Polynomial.eval (1 : ℝ)) hder
    have hvec : (fun j ↦ (f₀ j).eval 1) = ![1, 1] := by ext j; fin_cases j <;> simp [f₀]
    rw [eval_aeval_poly, hvec, Polynomial.eval_zero] at h0; simpa using h0

end Witnesses

end Papers.arxiv_2102_12275
