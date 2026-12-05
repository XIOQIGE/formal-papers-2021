module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import Papers.arxiv_2101_09881.MatrixCPApprox

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Corner Projection Perturbation, Inverse Square Roots, and CP Corner Maps

Near-orthogonality norm bounds, functional-calculus inverse square-root normalization inside
projection corners (`exists_near_proj_corner_invSqrt`), close-projection Cuntz subequivalence
(`cuntzSubequiv_of_proj_norm_sub_lt_one`), unitary intertwining distance estimates
(`norm_closeProjUnitary_sub_one_le`), and completely positive corner sandwich/cutoff maps
(`cornerSandwichCP`, `cornerUnitProjCP`, `cornerBetaMap`), formalized in Lean with standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».norm_sub_mul_of_nonneg_close`,
  `Papers.«arxiv-2101.09881».exists_near_proj_corner_invSqrt`,
  `Papers.«arxiv-2101.09881».cuntzSubequiv_of_proj_norm_sub_lt_one`,
  `Papers.«arxiv-2101.09881».norm_closeProjUnitary_sub_one_le`: quantitative projection
  perturbation, inverse-square-root normalization, Cuntz subequivalence, and close-projection
  unitary estimates.
- `Papers.«arxiv-2101.09881».cornerSandwichCP`,
  `Papers.«arxiv-2101.09881».cornerUnitProjCP`,
  `Papers.«arxiv-2101.09881».cornerBetaMap`: completely positive corner compression and unitary
  re-embedding maps with `@[simp]` evaluation APIs.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 1, cited permanence property (1) (line 111) and Section 2, Lemma 2.4 (`\label{lem:2.6}`,
  lines 172--176): corner projection homotopy and CP map re-normalization.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace Papers.arxiv_2101_09881

section CornerProjectionMaps

private lemma norm_mul_self_of_nonneg_sandwich {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {e x : A} (he : IsStarProjection e) (hx : 0 ≤ x) :
    ‖e * x‖ ≤ Real.sqrt ‖x‖ * Real.sqrt ‖e * x * e‖ := by
  let s : A := CFC.sqrt x
  have hs_nn : 0 ≤ s := CFC.sqrt_nonneg x
  have hs_sq : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have hs_sa : star s = s := hs_nn.isSelfAdjoint.star_eq
  have hes_sq : ‖e * s‖ ^ 2 = ‖e * x * e‖ := by
    rw [sq, ← CStarRing.norm_self_mul_star (x := e * s), star_mul, hs_sa, he.isSelfAdjoint.star_eq]
    congr 1; calc (e * s) * (s * e) = e * (s * s) * e := by noncomm_ring
      _ = e * x * e := by rw [hs_sq]
  have hs_norm : ‖s‖ ^ 2 = ‖x‖ := by
    rw [sq, ← CStarRing.norm_self_mul_star (x := s), hs_sa, hs_sq]
  have hes_norm : ‖e * s‖ = Real.sqrt ‖e * x * e‖ := by
    rw [← hes_sq, Real.sqrt_sq (norm_nonneg _)]
  have hs_norm' : ‖s‖ = Real.sqrt ‖x‖ := by
    rw [← hs_norm, Real.sqrt_sq (norm_nonneg _)]
  calc ‖e * x‖ = ‖e * (s * s)‖ := by rw [hs_sq]
    _ = ‖(e * s) * s‖ := by rw [mul_assoc]
    _ ≤ ‖e * s‖ * ‖s‖ := norm_mul_le _ _
    _ = Real.sqrt ‖x‖ * Real.sqrt ‖e * x * e‖ := by rw [hes_norm, hs_norm', mul_comm]

/-- If $e$ is a $*$-projection, $a, b \ge 0$ with $\|a\| \le 1$, and $\|a + b - (1 - e)\| \le r$,
then $\|e a\| \le \sqrt{r}$ and $\|a e\| \le \sqrt{r}$. -/
theorem norm_sub_mul_of_nonneg_close {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {e a b : A} (he : IsStarProjection e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1a : ‖a‖ ≤ 1) {r : ℝ} (hr : ‖a + b - (1 - e)‖ ≤ r) :
    ‖e * a‖ ≤ Real.sqrt r ∧ ‖a * e‖ ≤ Real.sqrt r := by
  have hnn_a : 0 ≤ e * a * e := he.isSelfAdjoint.conjugate_nonneg ha
  have hnn_b : 0 ≤ e * b * e := he.isSelfAdjoint.conjugate_nonneg hb
  have hsum : e * a * e + e * b * e = e * (a + b - (1 - e)) * e := by
    have h0 : e * (1 - e) * e = 0 := by
      calc e * (1 - e) * e = e * e - (e * e) * e := by noncomm_ring
        _ = 0 := by rw [he.isIdempotentElem.eq]; rw [he.isIdempotentElem.eq, sub_self]
    calc e * a * e + e * b * e = e * (a + b) * e := by noncomm_ring
      _ = e * (a + b) * e - e * (1 - e) * e := by rw [h0, sub_zero]
      _ = e * (a + b - (1 - e)) * e := by noncomm_ring
  have hle_sum : ‖e * a * e‖ ≤ ‖e * a * e + e * b * e‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right hnn_b) hnn_a
  have hbound : ‖e * a * e‖ ≤ r := by
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
    calc ‖e * a * e‖ ≤ ‖e * (a + b - (1 - e)) * e‖ := hsum ▸ hle_sum
      _ ≤ ‖e‖ * ‖a + b - (1 - e)‖ * ‖e‖ := norm_mul₃_le
      _ ≤ 1 * r * 1 := by
          refine mul_le_mul (mul_le_mul he.norm_le hr (norm_nonneg _) zero_le_one) he.norm_le
            (norm_nonneg _) (by positivity)
      _ = r := by ring
  have hL : ‖e * a‖ ≤ Real.sqrt r := by
    have h1 := norm_mul_self_of_nonneg_sandwich he ha
    have hsq1 : Real.sqrt ‖a‖ ≤ 1 := Real.sqrt_le_one.mpr h1a
    have hsq2 : Real.sqrt ‖e * a * e‖ ≤ Real.sqrt r := Real.sqrt_le_sqrt hbound
    calc ‖e * a‖ ≤ Real.sqrt ‖a‖ * Real.sqrt ‖e * a * e‖ := h1
      _ ≤ 1 * Real.sqrt r := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) zero_le_one
      _ = Real.sqrt r := one_mul _
  have hR : ‖a * e‖ ≤ Real.sqrt r := by
    have heq : star (e * a) = a * e := by
      rw [star_mul, he.isSelfAdjoint.star_eq, ha.isSelfAdjoint.star_eq]
    rw [← heq, norm_star]; exact hL
  exact ⟨hL, hR⟩

/-- Functional-calculus inverse square-root normalization in a projection corner `he.corner`:
if $x \in e A e$ is self-adjoint and $\|x - e\| < 1 / 2$, then $h = x^{-1/2} \in e A e$ satisfies
$h = h^*$, $h x h = 1_{e A e}$, and $\|h - e\| \le 2 \|x - e\|$. -/
theorem exists_near_proj_corner_invSqrt {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {e x : A} (he : IsStarProjection e) (hx_mem : x ∈ he.corner)
    (hx_sa : IsSelfAdjoint x) (hdist : ‖x - e‖ < 1 / 2) :
    ∃ h : he.corner, IsSelfAdjoint h ∧ h * ⟨x, hx_mem⟩ * h = 1 ∧
      ‖(h : A) - e‖ ≤ 2 * ‖x - e‖ := by
  let xc : he.corner := ⟨x, hx_mem⟩
  have hxc_sa : IsSelfAdjoint xc := Subtype.ext hx_sa.star_eq
  have hdist_c : ‖xc - 1‖ < 1 / 2 := by simpa [xc] using hdist
  have hsp : ∀ t ∈ spectrum ℝ xc, 1 / 2 < t := fun t ht ↦ by
    by_cases hnt : Nontrivial he.corner
    · have _ : NormOneClass he.corner := ⟨by
        change ‖e‖ = 1
        have hne : e ≠ 0 := fun h0 ↦ one_ne_zero (α := he.corner) (Subtype.ext (by
          change e = 0; exact h0))
        have hsq : ‖e‖ ^ 2 = ‖e‖ := by
          rw [sq, ← CStarRing.norm_self_mul_star, he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]
        have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hne
        nlinarith⟩
      have hle : |t - 1| ≤ ‖xc - 1‖ := by
        have h1 : t - 1 ∈ spectrum ℝ (xc - 1) := by
          rw [spectrum.mem_iff] at ht ⊢
          intro hu; apply ht
          have heq : algebraMap ℝ he.corner t - xc =
              algebraMap ℝ he.corner (t - 1) - (xc - 1) := by
            rw [map_sub, map_one]; abel
          exact heq ▸ hu
        simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem h1
      have hlt_abs : |t - 1| < 1 / 2 := hle.trans_lt hdist_c
      linarith [abs_lt.mp hlt_abs]
    · have : Subsingleton he.corner := not_nontrivial_iff_subsingleton.mp hnt
      rw [spectrum.of_subsingleton] at ht; exact absurd ht (Set.notMem_empty _)
  have hstr : IsStrictlyPositive xc :=
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr
      ⟨hxc_sa, fun t ht ↦ by linarith [hsp t ht]⟩
  let h : he.corner := xc ^ (-(1 / 2 : ℝ))
  have hh_sa : IsSelfAdjoint h := (CFC.rpow_nonneg (a := xc) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hmul : h * xc * h = 1 := by
    have hx1 : xc = xc ^ (1 : ℝ) := (CFC.rpow_one xc hstr.nonneg).symm
    calc h * xc * h = xc ^ (-(1 / 2 : ℝ)) * xc ^ (1 : ℝ) * xc ^ (-(1 / 2 : ℝ)) := by nth_rw 1 [hx1]
      _ = xc ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by
          rw [← CFC.rpow_add hstr.isUnit, ← CFC.rpow_add hstr.isUnit]
      _ = xc ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero xc hstr.nonneg
  have hnorm_le : ‖(h : A) - e‖ ≤ 2 * ‖x - e‖ := by
    have hcfc : h - 1 = cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) - 1) xc := by
      have hr : h = cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) xc :=
        CFC.rpow_eq_cfc_real (ha := hstr.nonneg)
      have hone : (1 : he.corner) = cfc (fun _ : ℝ ↦ (1 : ℝ)) xc := by
        have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) xc = algebraMap ℝ he.corner 1 :=
          cfc_const (1 : ℝ) xc hxc_sa
        rw [h1, map_one]
      rw [hr, hone,
        ← cfc_sub (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (fun _ : ℝ ↦ (1 : ℝ)) xc
          (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by
            linarith [hsp t ht]))
          continuousOn_const]
    have h_cfc_le : ‖cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) - 1) xc‖ ≤ 2 * ‖xc - 1‖ := by
      have hne_zero : (0 : ℝ) ≤ 2 * ‖xc - 1‖ := by positivity
      by_cases hnt : Nontrivial he.corner
      · have _ : NormOneClass he.corner := ⟨by
          change ‖e‖ = 1
          have hne : e ≠ 0 := fun h0 ↦ one_ne_zero (α := he.corner) (Subtype.ext (by
            change e = 0; exact h0))
          have hsq : ‖e‖ ^ 2 = ‖e‖ := by
            rw [sq, ← CStarRing.norm_self_mul_star, he.isSelfAdjoint.star_eq,
              he.isIdempotentElem.eq]
          have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hne
          nlinarith⟩
        refine norm_cfc_le hne_zero fun t ht ↦ ?_
        have ht_half : 1 / 2 < t := hsp t ht
        have ht_pos : 0 < t := by linarith
        have hsqt : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
          rw [Real.rpow_neg ht_pos.le, Real.sqrt_eq_rpow]
        have hval : |t ^ (-(1 / 2 : ℝ)) - 1| = |t - 1| / (Real.sqrt t * (Real.sqrt t + 1)) := by
          rw [hsqt]
          have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
          have hdiff : (Real.sqrt t)⁻¹ - 1 = (1 - t) / (Real.sqrt t * (Real.sqrt t + 1)) := by
            have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
            field_simp [hst_pos.ne', (by linarith : Real.sqrt t + 1 ≠ 0)]
            nlinarith [Real.mul_self_sqrt ht_pos.le]
          have hden_pos : 0 < Real.sqrt t * (Real.sqrt t + 1) := by positivity
          rw [hdiff, abs_div, abs_of_pos hden_pos, abs_sub_comm]
        have hden : (1 / 2 : ℝ) ≤ Real.sqrt t * (Real.sqrt t + 1) := by
          have hst2 : (1 / 2 : ℝ) < Real.sqrt t * Real.sqrt t := by
            rw [Real.mul_self_sqrt ht_pos.le]; exact ht_half
          nlinarith [Real.sqrt_nonneg t]
        have h_ab : |t - 1| ≤ ‖xc - 1‖ := by
          have h1 : t - 1 ∈ spectrum ℝ (xc - 1) := by
            rw [spectrum.mem_iff] at ht ⊢
            intro hu; apply ht
            have heq : algebraMap ℝ he.corner t - xc =
                algebraMap ℝ he.corner (t - 1) - (xc - 1) := by rw [map_sub, map_one]; abel
            exact heq ▸ hu
          simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem h1
        rw [Real.norm_eq_abs, hval]
        calc |t - 1| / (Real.sqrt t * (Real.sqrt t + 1))
            ≤ |t - 1| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
          _ = 2 * |t - 1| := by ring
          _ ≤ 2 * ‖xc - 1‖ := by gcongr
      · have : Subsingleton he.corner := not_nontrivial_iff_subsingleton.mp hnt
        rw [Subsingleton.elim (cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) - 1) xc) 0, norm_zero]
        exact hne_zero
    calc ‖(h : A) - e‖ = ‖h - 1‖ := rfl
      _ = ‖cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) - 1) xc‖ := congrArg norm hcfc
      _ ≤ 2 * ‖xc - 1‖ := h_cfc_le
      _ = 2 * ‖x - e‖ := rfl
  exact ⟨h, hh_sa, hmul, hnorm_le⟩

private lemma corner_subproj_mul_self {A : Type*} [CStarAlgebra A] {p r : A}
    (hp : IsStarProjection p) (hrp : p * r * p = r) : p * r = r ∧ r * p = r := by
  have hpr : p * r = r := by
    calc p * r = (p * p) * r * p := by nth_rw 1 [← hrp]; noncomm_ring
      _ = r := by rw [hp.isIdempotentElem.eq, hrp]
  have hrp_r : r * p = r := by
    calc r * p = p * r * (p * p) := by nth_rw 1 [← hrp]; noncomm_ring
      _ = r := by rw [hp.isIdempotentElem.eq, hrp]
  exact ⟨hpr, hrp_r⟩

/-- Conjugating any element by a subprojection $r$ of $p$ remains fixed under
$p \cdot - \cdot p$. -/
lemma mem_corner_of_subproj_sandwich {A : Type*} [CStarAlgebra A] {p r : A}
    (hp : IsStarProjection p) (hrp : p * r * p = r) (w : A) : p * (r * w * r) * p = r * w * r := by
  obtain ⟨hpr, hrp_r⟩ := corner_subproj_mul_self hp hrp
  calc p * (r * w * r) * p = (p * r) * w * (r * p) := by noncomm_ring
    _ = r * w * r := by rw [hpr, hrp_r]

/-- Sandwich completely positive map $a \mapsto h (e a e) h$ from $A$ into a projection corner
$e A e$. -/
@[expose] noncomputable def cornerSandwichCP {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {e : A} (he : IsStarProjection e) (h : he.corner)
    (hh : IsSelfAdjoint h) : A →CP he.corner where
  toLinearMap :=
    { toFun := fun a ↦ h * ⟨e * a * e, he.mul_mem_corner a⟩ * h
      map_add' := fun a b ↦ Subtype.ext <| by
        change (h : A) * (e * (a + b) * e) * (h : A) =
          (h : A) * (e * a * e) * (h : A) + (h : A) * (e * b * e) * (h : A)
        noncomm_ring
      map_smul' := fun c a ↦ Subtype.ext <| by
        change (h : A) * (e * (c • a) * e) * (h : A) =
          ((c • (h * ⟨e * a * e, he.mul_mem_corner a⟩ * h) : he.corner) : A)
        rw [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]; rfl }
  map_cstarMatrix_nonneg' n M hM := by
    let incl : he.corner →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype he.corner
    let midMap : A →ₗ[ℂ] he.corner :=
      { toFun := fun a ↦ ⟨e * a * e, he.mul_mem_corner a⟩
        map_add' := fun a b ↦ Subtype.ext <| by
          change e * (a + b) * e = e * a * e + e * b * e; noncomm_ring
        map_smul' := fun c a ↦ Subtype.ext <| by
          change e * (c • a) * e = ((c • (⟨e * a * e, he.mul_mem_corner a⟩ : he.corner) :
            he.corner) : A)
          rw [SetLike.val_smul, mul_smul_comm, smul_mul_assoc] }
    let hM' : CStarMatrix (Fin n) (Fin n) he.corner := M.map midMap
    let diagE : CStarMatrix (Fin n) (Fin n) A := CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ e)
    let diagH : CStarMatrix (Fin n) (Fin n) he.corner :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ h)
    have hhM'_nn : 0 ≤ hM' := by
      have hmap_A : CStarMatrix.mapₙₐ incl hM' = diagE * M * diagE := by
        ext i j
        simp only [hM', midMap, incl, diagE, CStarMatrix.mapₙₐ_apply,
          LinearMap.coe_mk, AddHom.coe_mk,
          CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
        simp
      have hdiag_sa : IsSelfAdjoint diagE := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [diagE, CStarMatrix.star_apply, he.isSelfAdjoint.star_eq]
        · simp [diagE, CStarMatrix.star_apply, hij, Ne.symm hij]
      have hA_nn : 0 ≤ CStarMatrix.mapₙₐ incl hM' := hmap_A ▸ hdiag_sa.conjugate_nonneg hM
      have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin n) incl) := fun _ _ heq ↦
        CStarMatrix.ext fun i j ↦ Subtype.ext (congrArg (fun N : CStarMatrix (Fin n) (Fin n) A ↦
          N i j) heq)
      exact (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ (n := Fin n) incl) hinj).mp
        (by simpa only [map_zero] using hA_nn)
    let outerMap : A →ₗ[ℂ] he.corner :=
      { toFun := fun a ↦ h * ⟨e * a * e, he.mul_mem_corner a⟩ * h
        map_add' := fun a b ↦ Subtype.ext <| by
          change (h : A) * (e * (a + b) * e) * (h : A) =
            (h : A) * (e * a * e) * (h : A) + (h : A) * (e * b * e) * (h : A)
          noncomm_ring
        map_smul' := fun c a ↦ Subtype.ext <| by
          change (h : A) * (e * (c • a) * e) * (h : A) =
            ((c • (h * ⟨e * a * e, he.mul_mem_corner a⟩ * h) : he.corner) : A)
          rw [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]; rfl }
    have hres : M.map outerMap = diagH * hM' * diagH := by
      ext i j
      simp only [outerMap, hM', midMap, diagH, CStarMatrix.map_apply, LinearMap.coe_mk,
        AddHom.coe_mk, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp
    have hdiag_h_sa : IsSelfAdjoint diagH := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [diagH, CStarMatrix.star_apply, hh.star_eq]
      · simp [diagH, CStarMatrix.star_apply, hij, Ne.symm hij]
    change 0 ≤ M.map outerMap
    rw [hres]; exact hdiag_h_sa.conjugate_nonneg hhM'_nn

/-- Definitional evaluation of `cornerSandwichCP`. -/
@[simp, grind =] lemma cornerSandwichCP_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {e : A} (he : IsStarProjection e) (h : he.corner)
    (hh : IsSelfAdjoint h) (a : A) :
    ((cornerSandwichCP he h hh a : he.corner) : A) = (h : A) * (e * a * e) * (h : A) := rfl

/-- Completely positive corner compression $x \mapsto r x r$ on `hp.corner` for a subprojection
$r \in p A p$. -/
@[expose] def cornerUnitProjCP {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p r : A} (hp : IsStarProjection p) (hr : IsStarProjection r)
    (hrp : p * r * p = r) : hp.corner →CP hp.corner where
  toLinearMap :=
    { toFun := fun x ↦ ⟨r * (x : A) * r, mem_corner_of_subproj_sandwich hp hrp (x : A)⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change r * ((x : A) + y) * r = r * (x : A) * r + r * (y : A) * r; noncomm_ring
      map_smul' := fun c x ↦ Subtype.ext <| by
        change r * (c • (x : A)) * r =
          ((c • (⟨r * (x : A) * r, mem_corner_of_subproj_sandwich hp hrp (x : A)⟩ :
            hp.corner) : hp.corner) : A)
        rw [SetLike.val_smul, mul_smul_comm, smul_mul_assoc] }
  map_cstarMatrix_nonneg' n M hM := by
    let rc : hp.corner := ⟨r, hrp⟩
    have hrc_sa : IsSelfAdjoint rc := Subtype.ext hr.isSelfAdjoint.star_eq
    let diagR : CStarMatrix (Fin n) (Fin n) hp.corner :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ rc)
    let rMap : hp.corner →ₗ[ℂ] hp.corner :=
      { toFun := fun x ↦ ⟨r * (x : A) * r, mem_corner_of_subproj_sandwich hp hrp (x : A)⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          change r * ((x : A) + y) * r = r * (x : A) * r + r * (y : A) * r; noncomm_ring
        map_smul' := fun c x ↦ Subtype.ext <| by
          change r * (c • (x : A)) * r = c • (r * (x : A) * r)
          rw [mul_smul_comm, smul_mul_assoc] }
    have hres : M.map rMap = diagR * M * diagR := by
      ext i j
      simp only [rMap, diagR, rc, CStarMatrix.map_apply, LinearMap.coe_mk, AddHom.coe_mk,
        CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp
    have hdiag_sa : IsSelfAdjoint diagR := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [diagR, CStarMatrix.star_apply, hrc_sa.star_eq]
      · simp [diagR, CStarMatrix.star_apply, hij, Ne.symm hij]
    change 0 ≤ M.map rMap
    rw [hres]; exact hdiag_sa.conjugate_nonneg hM

/-- Definitional evaluation of `cornerUnitProjCP`. -/
@[simp, grind =] lemma cornerUnitProjCP_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p r : A} (hp : IsStarProjection p) (hr : IsStarProjection r)
    (hrp : p * r * p = r) (x : hp.corner) :
    ((cornerUnitProjCP hp hr hrp x : hp.corner) : A) = r * (x : A) * r := rfl

/-- If $*$-projections $r, q$ satisfy $\|r q r - r\| < 1$, then $r \precsim_{\mathrm{Cu}} q$. -/
theorem cuntzSubequiv_of_proj_norm_sub_lt_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {r q : A} (hr : IsStarProjection r) (hq : IsStarProjection q)
    (hlt : ‖r * q * r - r‖ < 1) : CStarAlgebra.CuntzSubequiv r q := by
  have hmem : r * q * r ∈ hr.corner := hr.mul_mem_corner q
  have hsa : IsSelfAdjoint (r * q * r) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hr.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
      mul_assoc]
  let rc : hr.corner := ⟨r * q * r, hmem⟩
  have hrc_sa : IsSelfAdjoint rc := Subtype.ext hsa.star_eq
  have hsp : ∀ t ∈ spectrum ℝ rc, 0 < t := fun t ht ↦ by
    by_cases hnt : Nontrivial hr.corner
    · have _ : NormOneClass hr.corner := ⟨by
        change ‖r‖ = 1
        have hne : r ≠ 0 := fun h0 ↦ one_ne_zero (α := hr.corner) (Subtype.ext (by
          change r = 0; exact h0))
        have hsq : ‖r‖ ^ 2 = ‖r‖ := by
          rw [sq, ← CStarRing.norm_self_mul_star, hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
        have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hne
        nlinarith⟩
      have hle : |t - 1| ≤ ‖rc - 1‖ := by
        have h1 : t - 1 ∈ spectrum ℝ (rc - 1) := by
          rw [spectrum.mem_iff] at ht ⊢
          intro hu; apply ht
          have heq : algebraMap ℝ hr.corner t - rc =
              algebraMap ℝ hr.corner (t - 1) - (rc - 1) := by rw [map_sub, map_one]; abel
          exact heq ▸ hu
        simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem h1
      have hrc1 : ‖rc - 1‖ < 1 := hlt
      have hlt_abs : |t - 1| < 1 := hle.trans_lt hrc1
      linarith [abs_lt.mp hlt_abs]
    · have : Subsingleton hr.corner := not_nontrivial_iff_subsingleton.mp hnt
      rw [spectrum.of_subsingleton] at ht; exact absurd ht (Set.notMem_empty _)
  have hstr : IsStrictlyPositive rc :=
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr ⟨hrc_sa, hsp⟩
  let w : hr.corner := rc ^ (-(1 / 2 : ℝ))
  have hw_sa : IsSelfAdjoint w := (CFC.rpow_nonneg (a := rc) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hmul : w * rc * w = 1 := by
    have hx1 : rc = rc ^ (1 : ℝ) := (CFC.rpow_one rc hstr.nonneg).symm
    calc w * rc * w = rc ^ (-(1 / 2 : ℝ)) * rc ^ (1 : ℝ) * rc ^ (-(1 / 2 : ℝ)) := by nth_rw 1 [hx1]
      _ = rc ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by
          rw [← CFC.rpow_add hstr.isUnit, ← CFC.rpow_add hstr.isUnit]
      _ = rc ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero rc hstr.nonneg
  let z : A := q * r * (w : A)
  have hzz : star z * q * z = r := by
    have hz_eq : star z * q * z = ((w : A) * (r * q * r) * (w : A)) := by
      have hw_star : star (w : A) = (w : A) := congrArg Subtype.val hw_sa.star_eq
      dsimp [z]
      rw [star_mul, star_mul, hw_star, hr.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
      calc (w : A) * (r * q) * q * (q * r * (w : A))
          = (w : A) * r * ((q * q) * q) * r * (w : A) := by noncomm_ring
        _ = (w : A) * (r * q * r) * (w : A) := by
            rw [hq.isIdempotentElem.eq, hq.isIdempotentElem.eq]; noncomm_ring
    rw [hz_eq]; exact congrArg Subtype.val hmul
  exact hzz ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul q z

/-- Distance bound $\|u_{p,q} - 1\| \le 2 \|p - q\|$ for the standard close-projection unitary
`hp.closeProjUnitary hq hpq` when $\|p - q\| < 1$. -/
theorem norm_closeProjUnitary_sub_one_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ‖p - q‖ < 1) : ‖(hp.closeProjUnitary hq hpq : A) - 1‖ ≤ 2 * ‖p - q‖ := by
  nontriviality A
  set s : A := 1 - (p - q) ^ 2
  set h0 : A := s ^ (-(1 / 2 : ℝ))
  set u : A := (hp.closeProjUnitary hq hpq : A)
  have hs_pos : IsStrictlyPositive s := CStarAlgebra.isStrictlyPositive_one_sub_sq_sub hp hq hpq
  have hs_nonneg : 0 ≤ s := hs_pos.nonneg
  have hs_sa : IsSelfAdjoint s := hs_pos.isSelfAdjoint
  have hs_le_one : s ≤ 1 := by
    have hsq_nonneg : 0 ≤ (p - q) ^ 2 := by
      rw [sq]; nth_rw 1 [← (hp.isSelfAdjoint.sub hq.isSelfAdjoint).star_eq]
      exact star_mul_self_nonneg (p - q)
    exact sub_le_self 1 hsq_nonneg
  have hh0_sa : IsSelfAdjoint h0 := (CFC.rpow_nonneg (a := s) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hzs_h0 : Commute (star (CStarAlgebra.closeProjIntertwiner p q)) h0 := by
    let hz : Commute (CStarAlgebra.closeProjIntertwiner p q) h0 := by
      have h1 : Commute p s := by
        rw [commute_iff_eq]
        have a1 : p * (1 - (p - q) ^ 2) =
            p - (p * p) * p - p * (q * q) + (p * p) * q + p * q * p := by noncomm_ring
        have a2 : (1 - (p - q) ^ 2) * p =
            p - p * (p * p) - (q * q) * p + q * (p * p) + p * q * p := by noncomm_ring
        rw [a1, a2, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]; abel
      have h2 : Commute q s := by
        rw [commute_iff_eq]
        have a1 : q * (1 - (p - q) ^ 2) =
            q - (q * q) * q - q * (p * p) + (q * q) * p + q * p * q := by noncomm_ring
        have a2 : (1 - (p - q) ^ 2) * q =
            q - q * (q * q) - (p * p) * q + p * (q * q) + q * p * q := by noncomm_ring
        rw [a1, a2, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]; abel
      have hp_h0 : Commute p h0 := by
        rw [show h0 = cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) s from
          CFC.rpow_eq_cfc_real (ha := hs_nonneg)]
        exact (Commute.cfc_real h1.symm (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))).symm
      have hq_h0 : Commute q h0 := by
        rw [show h0 = cfc (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) s from
          CFC.rpow_eq_cfc_real (ha := hs_nonneg)]
        exact (Commute.cfc_real h2.symm (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))).symm
      exact (hq_h0.mul_left hp_h0).add_left
        (((Commute.one_left h0).sub_left hq_h0).mul_left ((Commute.one_left h0).sub_left hp_h0))
    have h := hz.star_star
    rwa [hh0_sa.star_eq] at h
  have hsum : CStarAlgebra.closeProjIntertwiner p q +
      star (CStarAlgebra.closeProjIntertwiner p q) = (2 : ℝ) • s := by
    rw [CStarAlgebra.star_closeProjIntertwiner hp.isSelfAdjoint hq.isSelfAdjoint,
      CStarAlgebra.closeProjIntertwiner_def, CStarAlgebra.closeProjIntertwiner_def, two_smul]
    have hsq : (p - q) ^ 2 = p * p + q * q - p * q - q * p := by noncomm_ring
    change q * p + (1 - q) * (1 - p) + (p * q + (1 - p) * (1 - q)) =
      (1 - (p - q) ^ 2) + (1 - (p - q) ^ 2)
    rw [hsq, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]; noncomm_ring
  have hs_h0 : s * h0 = s ^ (1 / 2 : ℝ) := by
    have hs1 : s = s ^ (1 : ℝ) := (CFC.rpow_one s hs_nonneg).symm
    calc s * h0 = s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by nth_rw 1 [hs1]
      _ = s ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hs_pos.isUnit).symm
      _ = s ^ (1 / 2 : ℝ) := by norm_num
  have hu_sub_sq : star (u - 1) * (u - 1) = (2 : ℝ) • (1 - s ^ (1 / 2 : ℝ)) := by
    have hu_sum : u + star u = (2 : ℝ) • (s * h0) := by
      change CStarAlgebra.closeProjIntertwiner p q * h0 +
        star (CStarAlgebra.closeProjIntertwiner p q * h0) = (2 : ℝ) • (s * h0)
      rw [star_mul, hh0_sa.star_eq, ← hzs_h0.eq, ← add_mul, hsum, smul_mul_assoc]
    have hu1 : star u * u = 1 := (hp.closeProjUnitary hq hpq).2.1
    calc star (u - 1) * (u - 1)
        = star u * u + 1 - (u + star u) := by rw [star_sub, star_one]; noncomm_ring
      _ = (2 : ℝ) • (1 : A) - (2 : ℝ) • (s ^ (1 / 2 : ℝ)) := by
          rw [hu1, hu_sum, hs_h0, two_smul ℝ (1 : A)]
      _ = (2 : ℝ) • (1 - s ^ (1 / 2 : ℝ)) := (smul_sub (2 : ℝ) 1 _).symm
  have hnorm_one_sub : ‖1 - s ^ (1 / 2 : ℝ)‖ ≤ ‖p - q‖ ^ 2 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t ^ (1 / 2 : ℝ)) (spectrum ℝ s) :=
      continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ .inr (by norm_num))
    have hcfc : 1 - s ^ (1 / 2 : ℝ) = cfc (fun t : ℝ ↦ 1 - t ^ (1 / 2 : ℝ)) s := by
      rw [CFC.rpow_eq_cfc_real (ha := hs_nonneg), ← cfc_const_one ℝ s hs_sa,
        ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) s continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ .inr (by norm_num))]
    rw [hcfc]
    refine norm_cfc_le (sq_nonneg _) fun t ht ↦ ?_
    have ht_pos : 0 < t :=
      (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hs_pos).2 t ht
    have ht_le1 : t ≤ 1 := by
      have h1 : ‖s‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg s hs_nonneg).mpr hs_le_one
      have h2 : ‖t‖ ≤ ‖s‖ := spectrum.norm_le_norm_of_mem ht
      rw [Real.norm_eq_abs, abs_of_pos ht_pos] at h2; exact h2.trans h1
    have ht_low : 1 - t ≤ ‖(p - q) ^ 2‖ := by
      have ht' : 1 - t ∈ spectrum ℝ ((p - q) ^ 2) := by
        rw [spectrum.mem_iff] at ht ⊢
        intro hu; apply ht
        have heq : algebraMap ℝ A t - s = -(algebraMap ℝ A (1 - t) - (p - q) ^ 2) := by
          dsimp [s]; rw [map_sub, map_one]; abel
        exact heq ▸ hu.neg
      have hnb := spectrum.norm_le_norm_of_mem ht'
      rw [Real.norm_eq_abs] at hnb
      exact (le_abs_self (1 - t)).trans hnb
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs]
    have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht_le1
    have ht_le_sqrt : t ≤ Real.sqrt t := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have h1 : Real.sqrt t * Real.sqrt t ≤ Real.sqrt t * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg t)
      linarith [show Real.sqrt t * Real.sqrt t = t from Real.mul_self_sqrt ht_pos.le]
    rw [abs_of_nonneg (by linarith)]
    calc 1 - Real.sqrt t ≤ 1 - t := by linarith
      _ ≤ ‖(p - q) ^ 2‖ := ht_low
      _ ≤ ‖p - q‖ ^ 2 := norm_pow_le (p - q) 2
  have hnorm_sq : ‖u - 1‖ ^ 2 ≤ 4 * ‖p - q‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hu_sub_sq, norm_smul, Real.norm_ofNat]
    nlinarith
  nlinarith [norm_nonneg (u - 1), norm_nonneg (p - q)]

/-- Sandwiching a corner subprojection element by any `h : hf.corner` remains in `hp.corner`. -/
lemma mem_corner_of_hf_sandwich {A : Type*} [CStarAlgebra A] {p f : A}
    (hp : IsStarProjection p) (hf : IsStarProjection f) (hfp : p * f * p = f)
    (h : hf.corner) (w : A) :
    (h : A) * (f * w * f) * (h : A) ∈ hp.corner := by
  obtain ⟨hfpL, hfpR⟩ := corner_subproj_mul_self hp hfp
  have hfhL : p * (h : A) = (h : A) := by
    have : f * (h : A) = (h : A) := congrArg Subtype.val (one_mul h)
    calc p * (h : A) = p * (f * (h : A)) := by rw [this]
      _ = (p * f) * (h : A) := by noncomm_ring
      _ = (h : A) := by rw [hfpL, this]
  have hfhR : (h : A) * p = (h : A) := by
    have : (h : A) * f = (h : A) := congrArg Subtype.val (mul_one h)
    calc (h : A) * p = ((h : A) * f) * p := by rw [this]
      _ = (h : A) * (f * p) := by noncomm_ring
      _ = (h : A) := by rw [hfpR, this]
  rw [hp.mem_corner_iff]
  calc p * ((h : A) * (f * w * f) * (h : A)) * p
      = (p * (h : A)) * (f * w * f) * ((h : A) * p) := by noncomm_ring
    _ = (h : A) * (f * w * f) * (h : A) := by rw [hfhL, hfhR]

/-- Unitary-conjugated, re-normalized completely positive map $z \mapsto h f (u \beta(z) u^*) f h$
mapping the corner `hq.corner` into `hp.corner`. -/
@[expose] noncomputable def cornerBetaMap {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {p : A} (hp : IsStarProjection p) {q : B} (hq : IsStarProjection q)
    (β : B →CP A) {f : A} (hf : IsStarProjection f) (hfp : p * f * p = f)
    (u : unitary A) (h : hf.corner) (hh : IsSelfAdjoint h) : hq.corner →CP hp.corner where
  toLinearMap :=
    { toFun := fun z ↦ ⟨(h : A) * (f * ((u : A) * β (z : B) * star (u : A)) * f) * (h : A),
        mem_corner_of_hf_sandwich hp hf hfp h ((u : A) * β (z : B) * star (u : A))⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| by
        change (h : A) * (f * ((u : A) * β ((z₁ : B) + (z₂ : B)) * star (u : A)) * f) * (h : A) =
          (h : A) * (f * ((u : A) * β (z₁ : B) * star (u : A)) * f) * (h : A) +
          (h : A) * (f * ((u : A) * β (z₂ : B) * star (u : A)) * f) * (h : A)
        rw [map_add]; noncomm_ring
      map_smul' := fun c z ↦ Subtype.ext <| by
        change (h : A) * (f * ((u : A) * β (c • (z : B)) * star (u : A)) * f) * (h : A) =
          ((c • (⟨(h : A) * (f * ((u : A) * β (z : B) * star (u : A)) * f) * (h : A),
            mem_corner_of_hf_sandwich hp hf hfp h ((u : A) * β (z : B) * star (u : A))⟩ :
            hp.corner) : hp.corner) : A)
        rw [SetLike.val_smul, map_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_mul_assoc, mul_smul_comm, smul_mul_assoc] }
  map_cstarMatrix_nonneg' n M hM := by
    let inclQ : hq.corner →⋆ₙₐ[ℂ] B := NonUnitalStarSubalgebraClass.subtype hq.corner
    let base : hq.corner →CP A :=
      compCP
        (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (Unitary.conjStarAlgAut ℂ A u))
        (compCP β (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap inclQ))
    let sand : A →CP hf.corner := cornerSandwichCP hf h hh
    let φ : hq.corner →CP hf.corner := compCP sand base
    let embed : hf.corner →⋆ₙₐ[ℂ] hp.corner :=
      { toFun := fun w ↦ ⟨(w : A), by
          have h1 : f * (w : A) * f = (w : A) := w.2
          rw [hp.mem_corner_iff, ← h1]; exact mem_corner_of_subproj_sandwich hp hfp (w : A)⟩
        map_smul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_star' := fun _ ↦ rfl }
    let ψ : hq.corner →CP hp.corner :=
      compCP (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap embed) φ
    have hnn_ψ : 0 ≤ M.map ψ := ψ.map_cstarMatrix_nonneg' n M hM
    let fullMap : hq.corner →ₗ[ℂ] hp.corner :=
      { toFun := fun z ↦ ⟨(h : A) * (f * ((u : A) * β (z : B) * star (u : A)) * f) * (h : A),
          mem_corner_of_hf_sandwich hp hf hfp h ((u : A) * β (z : B) * star (u : A))⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext <| by
          change (h : A) * (f * ((u : A) * β ((z₁ : B) + (z₂ : B)) * star (u : A)) * f) * (h : A) =
            (h : A) * (f * ((u : A) * β (z₁ : B) * star (u : A)) * f) * (h : A) +
            (h : A) * (f * ((u : A) * β (z₂ : B) * star (u : A)) * f) * (h : A)
          rw [map_add]; noncomm_ring
        map_smul' := fun c z ↦ Subtype.ext <| by
          change (h : A) * (f * ((u : A) * β (c • (z : B)) * star (u : A)) * f) * (h : A) =
            ((c • (⟨(h : A) * (f * ((u : A) * β (z : B) * star (u : A)) * f) * (h : A),
              mem_corner_of_hf_sandwich hp hf hfp h ((u : A) * β (z : B) * star (u : A))⟩ :
              hp.corner) : hp.corner) : A)
          rw [SetLike.val_smul, map_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
            smul_mul_assoc, mul_smul_comm, smul_mul_assoc] }
    have hres : M.map fullMap = M.map ψ := by ext i j; rfl
    change 0 ≤ M.map fullMap
    rw [hres]
    exact hnn_ψ

/-- Definitional evaluation of `cornerBetaMap`. -/
@[simp, grind =] lemma cornerBetaMap_apply {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {p : A} (hp : IsStarProjection p) {q : B} (hq : IsStarProjection q)
    (β : B →CP A) {f : A} (hf : IsStarProjection f) (hfp : p * f * p = f)
    (u : unitary A) (h : hf.corner) (hh : IsSelfAdjoint h) (z : hq.corner) :
    ((cornerBetaMap hp hq β hf hfp u h hh z : hp.corner) : A) =
      (h : A) * (f * ((u : A) * β (z : B) * star (u : A)) * f) * (h : A) := rfl

end CornerProjectionMaps

end Papers.arxiv_2101_09881
