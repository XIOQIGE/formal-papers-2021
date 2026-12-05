module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.HyperbolicDisks

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Nonplanar Drawings of Complete Graphs: Angular Resolution (Section 5, Theorem 6)

This module formalizes the perpendicular halving lines construction and Theorem 6 of David
Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`):

* **Perpendicular halving lines**: `exists_perp_halving_lines` partitions any finite point set
  `S ⊆ ℍ` (`4 ≤ S.card`) by two perpendicular geodesic lines so that two opposite open quadrants
  each contain at least `S.card / 4` points.
* **Theorem 6 (`thm:complete-angles`, `main.tex:289-300`)**: `theorem_complete_angles` proves that
  for every `c > 0`, every hyperbolic drawing of `K_n` with vertex-vertex resolution `≥ c` has
  angular resolution `O_c(1 / n ^ 2)`.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Two Perpendicular Halving Lines in `ℍ` -/

/-- Horizontal parabolic translation `z ↦ z + x₀` in `SL(2, ℝ)`. -/
private def vertTranslate (x₀ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, x₀; 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem vertTranslate_coe (x₀ : ℝ) :
    (vertTranslate x₀ : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x₀; 0, 1] := rfl

private theorem vertTranslate_smul_coe (x₀ : ℝ) (z : ℍ) :
    (((vertTranslate x₀ : PSL(2, ℝ)) • z : ℍ) : ℂ) = (z : ℂ) + x₀ := by
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.specialLinearGroup_apply]
  simp [vertTranslate_coe]

private theorem vertTranslate_inv_eq (x₀ : ℝ) :
    (vertTranslate x₀ : PSL(2, ℝ))⁻¹ = (vertTranslate (-x₀) : PSL(2, ℝ)) := by
  symm
  rw [eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul]
  have hmul : vertTranslate (-x₀) * vertTranslate x₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vertTranslate_coe, Matrix.mul_apply]
  rw [hmul, QuotientGroup.mk_one]

private theorem mem_leftHalfPlane_vertTranslate_iff (x₀ : ℝ) (z : ℍ) :
    z ∈ leftHalfPlane (vertTranslate x₀ : PSL(2, ℝ)) ↔ z.re < x₀ := by
  rw [mem_leftHalfPlane_iff, vertTranslate_inv_eq]
  have hre : (((vertTranslate (-x₀) : PSL(2, ℝ)) • z : ℍ)).re = z.re - x₀ := by
    have h := congrArg Complex.re (vertTranslate_smul_coe (-x₀) z)
    simpa [UpperHalfPlane.coe_re, sub_eq_add_neg] using h
  rw [hre, sub_lt_zero]

private theorem mem_rightHalfPlane_vertTranslate_iff (x₀ : ℝ) (z : ℍ) :
    z ∈ rightHalfPlane (vertTranslate x₀ : PSL(2, ℝ)) ↔ x₀ < z.re := by
  rw [mem_rightHalfPlane_iff, vertTranslate_inv_eq]
  have hre : (((vertTranslate (-x₀) : PSL(2, ℝ)) • z : ℍ)).re = z.re - x₀ := by
    have h := congrArg Complex.re (vertTranslate_smul_coe (-x₀) z)
    simpa [UpperHalfPlane.coe_re, sub_eq_add_neg] using h
  rw [hre, sub_pos]

private theorem sideForm_rotation_pi_div_four' (z : ℂ) :
    sideForm (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ)) z =
      (Complex.normSq z - 1) / 2 := by
  rw [sideForm_mk]
  have h00 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      Real.cos (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  have h01 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      Real.sin (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  have h10 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      -Real.sin (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  have h11 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      Real.cos (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
  rw [h00, h01, h10, h11, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (Complex.normSq z - 1) / 4 * h2

private theorem dilation_inv_smul_coe (t₀ : ℝ) (z : ℍ) :
    (((↑(Matrix.SpecialLinearGroup.dilation t₀) : PSL(2, ℝ))⁻¹ • z : ℍ) : ℂ) =
      ((Real.exp (-t₀) : ℝ) : ℂ) * (z : ℂ) := by
  rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
    UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have hexp : Real.exp (-t₀ / 2) / Real.exp (-(-t₀ / 2)) = Real.exp (-t₀) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [mul_div_right_comm, ← Complex.ofReal_div, hexp]

private theorem mem_leftHalfPlane_perpCircle_iff (x₀ t₀ : ℝ) (z : ℍ) :
    z ∈ leftHalfPlane ((vertTranslate x₀ : PSL(2, ℝ)) *
      ↑(Matrix.SpecialLinearGroup.dilation t₀) *
      ↑(Matrix.SpecialLinearGroup.rotation (π / 4))) ↔
      Complex.normSq ((z : ℂ) - x₀) < Real.exp (2 * t₀) := by
  set a : PSL(2, ℝ) := (vertTranslate x₀ : PSL(2, ℝ)) * ↑(Matrix.SpecialLinearGroup.dilation t₀)
  rw [← smul_leftHalfPlane a, Set.mem_smul_set_iff_inv_smul_mem,
    mem_leftHalfPlane_iff_sideForm_neg, sideForm_rotation_pi_div_four']
  have ha_coe : ((a⁻¹ • z : ℍ) : ℂ) = ((Real.exp (-t₀) : ℝ) : ℂ) * ((z : ℂ) - x₀) := by
    dsimp only [a]
    rw [mul_inv_rev, mul_smul, dilation_inv_smul_coe, vertTranslate_inv_eq,
      vertTranslate_smul_coe]
    simp [sub_eq_add_neg]
  rw [ha_coe, map_mul, Complex.normSq_ofReal]
  have hexp_pos : 0 < Real.exp (2 * t₀) := Real.exp_pos _
  have hprod : Real.exp (-t₀) * Real.exp (-t₀) * Real.exp (2 * t₀) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    simp [show -t₀ + -t₀ + 2 * t₀ = 0 by ring]
  constructor
  · intro h
    have hlt : Real.exp (-t₀) * Real.exp (-t₀) * Complex.normSq ((z : ℂ) - x₀) < 1 := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt hexp_pos
    nlinarith
  · intro h
    have hmul := mul_lt_mul_of_pos_left h (mul_pos (Real.exp_pos (-t₀)) (Real.exp_pos (-t₀)))
    nlinarith

private theorem mem_rightHalfPlane_perpCircle_iff (x₀ t₀ : ℝ) (z : ℍ) :
    z ∈ rightHalfPlane ((vertTranslate x₀ : PSL(2, ℝ)) *
      ↑(Matrix.SpecialLinearGroup.dilation t₀) *
      ↑(Matrix.SpecialLinearGroup.rotation (π / 4))) ↔
      Real.exp (2 * t₀) < Complex.normSq ((z : ℂ) - x₀) := by
  set a : PSL(2, ℝ) := (vertTranslate x₀ : PSL(2, ℝ)) * ↑(Matrix.SpecialLinearGroup.dilation t₀)
  rw [← smul_rightHalfPlane a, Set.mem_smul_set_iff_inv_smul_mem,
    mem_rightHalfPlane_iff_sideForm_pos, sideForm_rotation_pi_div_four']
  have ha_coe : ((a⁻¹ • z : ℍ) : ℂ) = ((Real.exp (-t₀) : ℝ) : ℂ) * ((z : ℂ) - x₀) := by
    dsimp only [a]
    rw [mul_inv_rev, mul_smul, dilation_inv_smul_coe, vertTranslate_inv_eq,
      vertTranslate_smul_coe]
    simp [sub_eq_add_neg]
  rw [ha_coe, map_mul, Complex.normSq_ofReal]
  have hexp_pos : 0 < Real.exp (2 * t₀) := Real.exp_pos _
  have hprod : Real.exp (-t₀) * Real.exp (-t₀) * Real.exp (2 * t₀) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    simp [show -t₀ + -t₀ + 2 * t₀ = 0 by ring]
  constructor
  · intro h
    have hgt : 1 < Real.exp (-t₀) * Real.exp (-t₀) * Complex.normSq ((z : ℂ) - x₀) := by linarith
    have hmul := mul_lt_mul_of_pos_right hgt hexp_pos
    nlinarith
  · intro h
    have hmul := mul_lt_mul_of_pos_left h (mul_pos (Real.exp_pos (-t₀)) (Real.exp_pos (-t₀)))
    nlinarith

/-- Any nonzero real quadratic polynomial `A t ^ 2 + B t + C = 0` has at most 2 real roots. -/
private theorem finite_quadratic_roots {A B C : ℝ} (hne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ({t : ℝ | A * t ^ 2 + B * t + C = 0}).Finite := by
  by_cases hA : A = 0
  · subst hA
    by_cases hB : B = 0
    · subst hB
      have hC : C ≠ 0 := by tauto
      have : {t : ℝ | 0 * t ^ 2 + 0 * t + C = 0} = ∅ := by
        ext t; simp [hC]
      rw [this]; exact Set.finite_empty
    · refine (Set.finite_singleton (-C / B)).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq, zero_mul, zero_add] at ht
      simp only [Set.mem_singleton_iff]
      field_simp [hB]; linarith
  · -- At most 2 roots: pick any root `r₁` if nonempty, else empty!
    by_cases hempty : ({t : ℝ | A * t ^ 2 + B * t + C = 0}).Nonempty
    · rcases hempty with ⟨r₁, hr₁⟩
      simp only [Set.mem_ofPred_eq] at hr₁
      refine (Set.finite_singleton r₁ |>.union (Set.finite_singleton (-B / A - r₁))).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      simp only [Set.mem_union, Set.mem_singleton_iff]
      have hfac : (t - r₁) * (A * (t + r₁) + B) = 0 := by linear_combination ht - hr₁
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · right; field_simp [hA]; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hempty]; exact Set.finite_empty

/-- For any finite subset `S ⊆ ℍ`, there is a rotation angle `θ` making `z ↦ (rotation θ • z).re`
injective on `S`. -/
private theorem exists_rotation_injOn_re (S : Finset ℍ) :
    ∃ θ : ℝ, Set.InjOn (fun z : ℍ ↦ ((↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ)) • z).re)
      (S : Set ℍ) := by
  -- For any `z ≠ w`, `{t : ℝ | (rotation (arctan t) • z).re = (rotation (arctan t) • w).re}` is
  -- contained in the root set of a nonzero quadratic in `t`.
  have hpair : ∀ z w : ℍ, z ≠ w →
      ({t : ℝ |
        ((↑(Matrix.SpecialLinearGroup.rotation (Real.arctan t)) : PSL(2, ℝ)) • z).re =
        ((↑(Matrix.SpecialLinearGroup.rotation (Real.arctan t)) : PSL(2, ℝ)) • w).re}).Finite := by
    intro z w hzw
    set A : ℝ := (((z : ℂ) - w) * starRingEnd ℂ ((z : ℂ) * w)).re
    set B : ℝ := -(((z : ℂ) - w) * starRingEnd ℂ ((z : ℂ) + w)).re
    set C : ℝ := ((z : ℂ) - w).re
    have hne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
      by_cases hC : C ≠ 0
      · exact Or.inr (Or.inr hC)
      · push Not at hC
        right; left
        have hre : z.re = w.re := by
          dsimp only [C] at hC; simp only [Complex.sub_re, UpperHalfPlane.coe_re] at hC; linarith
        have him : z.im ≠ w.im := fun him ↦ hzw (UpperHalfPlane.ext (Complex.ext hre him))
        have hB_eq : B = -(z.im - w.im) * (z.im + w.im) := by
          dsimp only [B]
          simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
            Complex.conj_im, Complex.add_re, Complex.add_im, UpperHalfPlane.coe_re,
            UpperHalfPlane.coe_im, hre, sub_self, zero_mul, zero_sub]
          ring
        rw [hB_eq]
        exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr him))
          (by linarith [z.im_pos, w.im_pos])
    refine (finite_quadratic_roots hne).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    set θ := Real.arctan t
    have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos t
    have htan : Real.sin θ / Real.cos θ = t := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hsin : Real.sin θ = t * Real.cos θ := by
      rw [← htan, div_mul_cancel₀ _ hcos_pos.ne']
    have hrot_coe : ∀ u : ℍ,
        (((↑(Matrix.SpecialLinearGroup.rotation θ) : PSL(2, ℝ)) • u : ℍ) : ℂ) =
          ((u : ℂ) + t) / (-(t : ℂ) * u + 1) := by
      intro u
      rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
      have h00 : (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
          Real.cos θ := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
      have h01 : (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
          Real.sin θ := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
      have h10 : (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
          -Real.sin θ := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
      have h11 : (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          Real.cos θ := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
      simp only [Algebra.algebraMap_self, RingHom.id_apply, h00, h01, h10, h11, hsin]
      have hcos_c : Complex.cos (θ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'
      have hden_ne : -(t : ℂ) * (u : ℂ) + 1 ≠ 0 := by
        intro h0
        have him0 := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, zero_mul, add_zero, neg_zero,
          UpperHalfPlane.coe_im, Complex.zero_im] at him0
        have ht0 : t = 0 := by
          rcases mul_eq_zero.mp (by linarith : t * u.im = 0) with h | h
          · exact h
          · exact absurd h u.im_pos.ne'
        rw [ht0] at h0; simp at h0
      have hden2 : -((t * Real.cos θ : ℝ) : ℂ) * (u : ℂ) + (Real.cos θ : ℂ) =
          (Real.cos θ : ℂ) * (-(t : ℂ) * (u : ℂ) + 1) := by push_cast; ring
      have hnum2 : (Real.cos θ : ℂ) * (u : ℂ) + ((t * Real.cos θ : ℝ) : ℂ) =
          (Real.cos θ : ℂ) * ((u : ℂ) + (t : ℂ)) := by push_cast; ring
      push_cast at hden2 hnum2 ⊢
      rw [hnum2, hden2, mul_div_mul_left _ _ hcos_c]
    have hdz : -(t : ℂ) * (z : ℂ) + 1 ≠ 0 := by
      intro h0
      have him0 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, zero_mul, add_zero, neg_zero,
        UpperHalfPlane.coe_im, Complex.zero_im] at him0
      have ht0 : t = 0 := (mul_eq_zero.mp (by linarith : t * z.im = 0)).resolve_right z.im_pos.ne'
      rw [ht0] at h0; simp at h0
    have hdw : -(t : ℂ) * (w : ℂ) + 1 ≠ 0 := by
      intro h0
      have him0 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, zero_mul, add_zero, neg_zero,
        UpperHalfPlane.coe_im, Complex.zero_im] at him0
      have ht0 : t = 0 := (mul_eq_zero.mp (by linarith : t * w.im = 0)).resolve_right w.im_pos.ne'
      rw [ht0] at h0; simp at h0
    have hdiff_re : ((((z : ℂ) + t) / (-(t : ℂ) * z + 1)) -
        (((w : ℂ) + t) / (-(t : ℂ) * w + 1))).re = 0 := by
      rw [Complex.sub_re, ← hrot_coe z, ← hrot_coe w, UpperHalfPlane.coe_re, UpperHalfPlane.coe_re]
      linarith
    have hdiff_eq : (((z : ℂ) + t) / (-(t : ℂ) * z + 1)) - (((w : ℂ) + t) / (-(t : ℂ) * w + 1)) =
        ((1 + (t : ℂ) ^ 2) * ((z : ℂ) - w)) / ((-(t : ℂ) * z + 1) * (-(t : ℂ) * w + 1)) := by
      rw [div_sub_div _ _ hdz hdw]; congr 1; ring
    rw [hdiff_eq] at hdiff_re
    set D : ℂ := (-(t : ℂ) * z + 1) * (-(t : ℂ) * w + 1)
    have hD_ne : D ≠ 0 := mul_ne_zero hdz hdw
    have hns_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD_ne
    have hdiv_re : (((1 + (t : ℂ) ^ 2) * ((z : ℂ) - w)) / D).re =
        (((1 + (t : ℂ) ^ 2) * ((z : ℂ) - w)) * starRingEnd ℂ D).re / Complex.normSq D := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hdiv_re, div_eq_zero_iff] at hdiff_re
    have hnum_zero : (((1 + (t : ℂ) ^ 2) * ((z : ℂ) - w)) * starRingEnd ℂ D).re = 0 :=
      hdiff_re.resolve_right hns_pos.ne'
    have h1t2 : (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [mul_assoc, h1t2, Complex.re_ofReal_mul] at hnum_zero
    have hprod_zero : (((z : ℂ) - w) * starRingEnd ℂ D).re = 0 :=
      (mul_eq_zero.mp hnum_zero).resolve_left (by positivity)
    have hD_conj : starRingEnd ℂ D =
        ((t ^ 2 : ℝ) : ℂ) * starRingEnd ℂ ((z : ℂ) * w) -
        ((t : ℝ) : ℂ) * starRingEnd ℂ ((z : ℂ) + w) + 1 := by
      dsimp only [D]
      simp only [map_mul, map_add, map_neg, map_one, Complex.conj_ofReal]
      push_cast; ring
    rw [hD_conj, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc,
      mul_comm ((z : ℂ) - w) ((t ^ 2 : ℝ) : ℂ), mul_comm ((z : ℂ) - w) ((t : ℝ) : ℂ),
      mul_assoc, mul_assoc, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hprod_zero
    dsimp only [A, B, C]
    linarith
  set Bad : Set ℝ := ⋃ z ∈ S, ⋃ w ∈ S, ⋃ (_ : z ≠ w),
    {t : ℝ |
      ((↑(Matrix.SpecialLinearGroup.rotation (Real.arctan t)) : PSL(2, ℝ)) • z).re =
      ((↑(Matrix.SpecialLinearGroup.rotation (Real.arctan t)) : PSL(2, ℝ)) • w).re}
  have hBad_fin : Bad.Finite :=
    S.finite_toSet.biUnion fun z _ ↦
      S.finite_toSet.biUnion fun w _ ↦
        Set.finite_iUnion fun hzw ↦ hpair z w hzw
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hBad_fin).nonempty
  refine ⟨Real.arctan t, fun z hz w hw heq ↦ ?_⟩
  by_contra hzw
  apply ht.2
  simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨z, hz, w, hw, hzw, heq⟩

/-- Given a `2m`-element finite set `S` (`m ≥ 1`) and a function `f : ℍ → ℝ` injective on `S`,
there is an open interval `(a, b)` splitting `S` cleanly into `m` elements `< a` (actually `≤ a`)
and `m` elements `≥ b`. -/
private theorem exists_median_gap {f : ℍ → ℝ} {S : Finset ℍ} {m : ℕ}
    (hm : 1 ≤ m) (hcard : S.card = 2 * m) (hinj : Set.InjOn f (S : Set ℍ)) :
    ∃ a b : ℝ, a < b ∧
      ∀ x₀ ∈ Set.Ioo a b,
        (S.filter (fun z ↦ f z < x₀)).card = m ∧
        (S.filter (fun z ↦ x₀ < f z)).card = m := by
  classical
  set img := S.image f
  have himg_card : img.card = 2 * m := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let e : Fin (2 * m) ↪o ℝ := img.orderEmbOfFin himg_card
  set a := e ⟨m - 1, by omega⟩
  set b := e ⟨m, by omega⟩
  have hab : a < b := e.strictMono (show (⟨m - 1, by omega⟩ : Fin (2 * m)) < ⟨m, by omega⟩ by
    simp [Fin.lt_def]; omega)
  refine ⟨a, b, hab, fun x₀ hx₀ ↦ ?_⟩
  have hmem_e : ∀ z ∈ S, ∃ i : Fin (2 * m), e i = f z := fun z hz ↦ by
    have hmem : f z ∈ (img : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem f hz)
    rw [← Finset.range_orderEmbOfFin img himg_card] at hmem
    rcases hmem with ⟨i, hi⟩
    exact ⟨i, hi⟩
  have hlt_iff : ∀ z ∈ S, f z < x₀ ↔ f z ≤ a := fun z hz ↦ by
    obtain ⟨i, hi⟩ := hmem_e z hz
    rw [← hi]
    constructor
    · intro hlt
      by_contra hgt; push Not at hgt
      have hi_gt : (⟨m - 1, by omega⟩ : Fin (2 * m)) < i := by
        by_contra hle; push Not at hle
        exact hgt.not_ge (e.monotone hle)
      have hi_ge : (⟨m, by omega⟩ : Fin (2 * m)) ≤ i := by
        simp only [Fin.lt_def, Fin.le_def] at hi_gt ⊢; omega
      have : b ≤ e i := e.monotone hi_ge
      linarith [hx₀.2]
    · intro hle; linarith [hx₀.1]
  have hgt_iff : ∀ z ∈ S, x₀ < f z ↔ b ≤ f z := fun z hz ↦ by
    obtain ⟨i, hi⟩ := hmem_e z hz
    rw [← hi]
    constructor
    · intro hgt
      by_contra hlt; push Not at hlt
      have hi_lt : i < (⟨m, by omega⟩ : Fin (2 * m)) := by
        by_contra hge; push Not at hge
        exact hlt.not_ge (e.monotone hge)
      have hi_le : i ≤ (⟨m - 1, by omega⟩ : Fin (2 * m)) := by
        simp only [Fin.lt_def, Fin.le_def] at hi_lt ⊢; omega
      have : e i ≤ a := e.monotone hi_le
      linarith [hx₀.1]
    · intro hge; linarith [hx₀.2]
  have hcard_lt : (S.filter (fun z ↦ f z < x₀)).card = m := by
    have h1 : (S.filter (fun z ↦ f z < x₀)).image f =
        (Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m)).image e := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, ⟨hzS, hlt⟩, rfl⟩
        obtain ⟨i, hi⟩ := hmem_e z hzS
        refine ⟨i, ?_, hi⟩
        have hle : e i ≤ a := hi ▸ (hlt_iff z hzS).mp hlt
        have hi_le : i ≤ ⟨m - 1, by omega⟩ := e.le_iff_le.mp hle
        simp only [Fin.le_def] at hi_le; omega
      · rintro ⟨i, hi_lt, rfl⟩
        have hmem : e i ∈ img := by
          have hmem' : e i ∈ (img : Set ℝ) := by
            rw [← Finset.range_orderEmbOfFin img himg_card]; exact ⟨i, rfl⟩
          exact Finset.mem_coe.mp hmem'
        rcases Finset.mem_image.mp hmem with ⟨z, hzS, hfz⟩
        refine ⟨z, ⟨hzS, (hlt_iff z hzS).mpr ?_⟩, hfz⟩
        rw [hfz]
        exact e.monotone (show i ≤ ⟨m - 1, by omega⟩ by simp [Fin.le_def]; omega)
    have hinj_sub : Set.InjOn f ((S.filter (fun z ↦ f z < x₀)) : Set ℍ) :=
      hinj.mono (by intro z hz; exact (Finset.mem_filter.mp hz).1)
    rw [← Finset.card_image_of_injOn hinj_sub, h1,
      Finset.card_image_of_injective _ e.injective]
    have hbij : (Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m)).card = m := by
      have : (Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m)) =
          (Finset.univ : Finset (Fin m)).map
            ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hbij
  have hcard_gt : (S.filter (fun z ↦ x₀ < f z)).card = m := by
    have hdisj : Disjoint (S.filter (fun z ↦ f z < x₀)) (S.filter (fun z ↦ x₀ < f z)) := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; linarith
    have hunion : S.filter (fun z ↦ f z < x₀) ∪ S.filter (fun z ↦ x₀ < f z) = S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        by_cases hlt : f z < x₀
        · exact Or.inl ⟨hz, hlt⟩
        · right; refine ⟨hz, ?_⟩
          obtain ⟨i, hi⟩ := hmem_e z hz
          have hnot_le : ¬ f z ≤ a := fun hle ↦ hlt ((hlt_iff z hz).mpr hle)
          have hi_gt : (⟨m - 1, by omega⟩ : Fin (2 * m)) < i := by
            by_contra hle; push Not at hle; exact hnot_le (hi ▸ e.monotone hle)
          have hi_ge : (⟨m, by omega⟩ : Fin (2 * m)) ≤ i := by
            simp only [Fin.lt_def, Fin.le_def] at hi_gt ⊢; omega
          have : b ≤ f z := hi ▸ e.monotone hi_ge
          linarith [hx₀.2]
    have hsum : (S.filter (fun z ↦ f z < x₀)).card + (S.filter (fun z ↦ x₀ < f z)).card =
        S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  exact ⟨hcard_lt, hcard_gt⟩

/-- **Perpendicular halving lines in `ℍ`** (used in Theorems 6 and 7): any finite set `S : Finset ℍ`
with `4 ≤ S.card` can be partitioned by two perpendicular geodesic lines crossing at `x` so that
two opposite open quadrants (`leftHalfPlane g₁ ∩ leftHalfPlane g₂` and
`rightHalfPlane g₁ ∩ rightHalfPlane g₂`) each contain at least `S.card / 4` points of `S`. -/
theorem exists_perp_halving_lines {S : Finset ℍ} (hcard : 4 ≤ S.card) :
    ∃ (g₁ g₂ : PSL(2, ℝ)) (t₁ t₂ : ℝ) (x : ℍ) (Q₁ Q₂ : Finset ℍ),
      geodesicLine g₁ t₁ = x ∧
      geodesicLine g₂ t₂ = x ∧
      geodesicAngle (g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁))
        (g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)) = π / 2 ∧
      Q₁ ⊆ S ∧ Q₂ ⊆ S ∧
      S.card / 4 ≤ Q₁.card ∧ S.card / 4 ≤ Q₂.card ∧
      (∀ z ∈ Q₁, z ∈ leftHalfPlane g₁ ∧ z ∈ leftHalfPlane g₂) ∧
      (∀ w ∈ Q₂, w ∈ rightHalfPlane g₁ ∧ w ∈ rightHalfPlane g₂) := by
  classical
  -- Step 1: Rotate `S` so all real parts are distinct, and pick an even subset `S'` of size `2m`.
  obtain ⟨θ, hθ_inj⟩ := exists_rotation_injOn_re S
  set rot : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation θ)
  set Srot : Finset ℍ := S.image (rot • ·)
  have hSrot_card : Srot.card = S.card :=
    Finset.card_image_of_injective S (MulAction.injective rot)
  set m : ℕ := S.card / 2
  have hm_ge2 : 2 ≤ m := by omega
  have h2m_le : 2 * m ≤ Srot.card := by omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq h2m_le
  have hre_inj : Set.InjOn (fun z : ℍ ↦ z.re) (S' : Set ℍ) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (hS'_sub ha) with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp (hS'_sub hb) with ⟨b₀, hb₀, rfl⟩
    exact congrArg (rot • ·) (hθ_inj ha₀ hb₀ hab)
  -- Step 2: Find an open interval `(a, b)` splitting `S'` in half by `re`.
  obtain ⟨a, b, hab, hre_split⟩ := exists_median_gap (by omega : 1 ≤ m) hS'_card hre_inj
  -- Step 3: Pick `x₀ ∈ (a, b)` making `z ↦ normSq (z - x₀)` injective on `S'`.
  have hbad_x0_fin :
      (⋃ z ∈ S', ⋃ w ∈ S', ⋃ (_ : z ≠ w),
        {x₀ : ℝ | Complex.normSq ((z : ℂ) - x₀) = Complex.normSq ((w : ℂ) - x₀)}).Finite := by
    refine S'.finite_toSet.biUnion fun z hz ↦ S'.finite_toSet.biUnion fun w hw ↦
      Set.finite_iUnion fun hzw ↦ ?_
    have hre_ne : z.re ≠ w.re := fun h ↦ hzw (hre_inj hz hw h)
    have hlin : ∀ x₀ : ℝ, Complex.normSq ((z : ℂ) - x₀) = Complex.normSq ((w : ℂ) - x₀) →
        x₀ = (z.re ^ 2 + z.im ^ 2 - (w.re ^ 2 + w.im ^ 2)) / (2 * (z.re - w.re)) := by
      intro x₀ h
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
      have hne2 : 2 * (z.re - w.re) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hre_ne)
      field_simp [hne2]; linarith
    exact (Set.finite_singleton _).subset fun x₀ hx₀ ↦ hlin x₀ hx₀
  obtain ⟨x₀, hx₀_Ioo, hx₀_good⟩ := ((Set.Ioo_infinite hab).sdiff hbad_x0_fin).nonempty
  have hns_inj : Set.InjOn (fun z : ℍ ↦ Complex.normSq ((z : ℂ) - x₀)) (S' : Set ℍ) := by
    intro z hz w hw hns
    by_contra hzw
    apply hx₀_good
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨z, hz, w, hw, hzw, hns⟩
  -- Step 4: Split `S'` in half by `normSq (z - x₀)` at `R₀ > 0`, and set `t₀ = log √R₀`.
  obtain ⟨R₁, R₂, hR12, hns_split⟩ := exists_median_gap (by omega : 1 ≤ m) hS'_card hns_inj
  have hR2_pos : 0 < R₂ := by
    have hne : (S'.filter (fun z : ℍ ↦
        Complex.normSq ((z : ℂ) - x₀) < (R₁ + R₂) / 2)).Nonempty :=
      Finset.card_pos.mp (by rw [(hns_split _ ⟨by linarith, by linarith⟩).1]; omega)
    rcases hne with ⟨z, hz⟩
    have hlt := (Finset.mem_filter.mp hz).2
    have hpos : 0 < Complex.normSq ((z : ℂ) - x₀) := by
      rw [Complex.normSq_apply]; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero,
        UpperHalfPlane.coe_im]
      nlinarith [z.im_pos]
    linarith
  set R₀ : ℝ := max (R₁ + (R₂ - R₁) / 2) (R₂ / 2)
  have hR0_Ioo : R₀ ∈ Set.Ioo R₁ R₂ := by
    dsimp only [R₀]
    constructor
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (by linarith)
  have hR0_pos : 0 < R₀ := lt_of_lt_of_le (half_pos hR2_pos) (le_max_right _ _)
  set t₀ : ℝ := Real.log (Real.sqrt R₀)
  have hexp2t0 : Real.exp (2 * t₀) = R₀ := by
    dsimp only [t₀]
    rw [show 2 * Real.log (Real.sqrt R₀) = Real.log (Real.sqrt R₀) + Real.log (Real.sqrt R₀) by
      ring, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hR0_pos), Real.mul_self_sqrt hR0_pos.le]
  -- Step 5: Define the two perpendicular lines in the rotated frame and count the 4 quadrants!
  set h₁ : PSL(2, ℝ) := (vertTranslate x₀ : PSL(2, ℝ))
  set h₂ : PSL(2, ℝ) := h₁ * ↑(Matrix.SpecialLinearGroup.dilation t₀) *
    ↑(Matrix.SpecialLinearGroup.rotation (π / 4))
  set LL : Finset ℍ := S'.filter (fun z : ℍ ↦ z.re < x₀ ∧ Complex.normSq ((z : ℂ) - x₀) < R₀)
  set LR : Finset ℍ := S'.filter (fun z : ℍ ↦ z.re < x₀ ∧ R₀ < Complex.normSq ((z : ℂ) - x₀))
  set RL : Finset ℍ := S'.filter (fun z : ℍ ↦ x₀ < z.re ∧ Complex.normSq ((z : ℂ) - x₀) < R₀)
  set RR : Finset ℍ := S'.filter (fun z : ℍ ↦ x₀ < z.re ∧ R₀ < Complex.normSq ((z : ℂ) - x₀))
  obtain ⟨hL_card, hR_card⟩ := hre_split x₀ hx₀_Ioo
  obtain ⟨hIn_card, hOut_card⟩ := hns_split R₀ hR0_Ioo
  have hno_on_ns : ∀ z ∈ S', Complex.normSq ((z : ℂ) - x₀) ≠ R₀ := by
    intro z hz heq
    have hdisj : Disjoint (S'.filter (fun w : ℍ ↦ Complex.normSq ((w : ℂ) - x₀) < R₀))
        (S'.filter (fun w : ℍ ↦ R₀ < Complex.normSq ((w : ℂ) - x₀))) := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; linarith
    have hcard_u : (S'.filter (fun w : ℍ ↦ Complex.normSq ((w : ℂ) - x₀) < R₀) ∪
        S'.filter (fun w : ℍ ↦ R₀ < Complex.normSq ((w : ℂ) - x₀))).card = S'.card := by
      rw [Finset.card_union_of_disjoint hdisj, hIn_card, hOut_card, hS'_card]; ring
    have heq_u : S'.filter (fun w : ℍ ↦ Complex.normSq ((w : ℂ) - x₀) < R₀) ∪
        S'.filter (fun w : ℍ ↦ R₀ < Complex.normSq ((w : ℂ) - x₀)) = S' :=
      Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (le_of_eq hcard_u.symm)
    have hz_u : z ∈ S'.filter (fun w : ℍ ↦ Complex.normSq ((w : ℂ) - x₀) < R₀) ∪
        S'.filter (fun w : ℍ ↦ R₀ < Complex.normSq ((w : ℂ) - x₀)) := heq_u.symm ▸ hz
    rcases Finset.mem_union.mp hz_u with h1 | h2
    · exact absurd heq (Finset.mem_filter.mp h1).2.ne
    · exact absurd heq.symm (Finset.mem_filter.mp h2).2.ne
  have hno_on_re : ∀ z ∈ S', z.re ≠ x₀ := by
    intro z hz heq
    have hdisj : Disjoint (S'.filter (fun w ↦ w.re < x₀)) (S'.filter (fun w ↦ x₀ < w.re)) := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; linarith
    have hcard_u : (S'.filter (fun w ↦ w.re < x₀) ∪ S'.filter (fun w ↦ x₀ < w.re)).card =
        S'.card := by
      rw [Finset.card_union_of_disjoint hdisj, hL_card, hR_card, hS'_card]; ring
    have heq_u : S'.filter (fun w ↦ w.re < x₀) ∪ S'.filter (fun w ↦ x₀ < w.re) = S' :=
      Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (le_of_eq hcard_u.symm)
    have hz_u : z ∈ S'.filter (fun w ↦ w.re < x₀) ∪ S'.filter (fun w ↦ x₀ < w.re) :=
      heq_u.symm ▸ hz
    rcases Finset.mem_union.mp hz_u with h1 | h2
    · exact absurd heq (Finset.mem_filter.mp h1).2.ne
    · exact absurd heq.symm (Finset.mem_filter.mp h2).2.ne
  have hLL_LR : LL.card + LR.card = m := by
    have hd : Disjoint LL LR := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hd, ← hL_card]
    congr 1; ext z; simp only [LL, LR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, h1, _⟩ | ⟨h, h1, _⟩) <;> exact ⟨h, h1⟩
    · rintro ⟨hz, hre⟩
      rcases lt_or_gt_of_ne (hno_on_ns z hz) with h | h
      · exact Or.inl ⟨hz, hre, h⟩
      · exact Or.inr ⟨hz, hre, h⟩
  have hRL_RR : RL.card + RR.card = m := by
    have hd : Disjoint RL RR := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hd, ← hR_card]
    congr 1; ext z; simp only [RL, RR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, h1, _⟩ | ⟨h, h1, _⟩) <;> exact ⟨h, h1⟩
    · rintro ⟨hz, hre⟩
      rcases lt_or_gt_of_ne (hno_on_ns z hz) with h | h
      · exact Or.inl ⟨hz, hre, h⟩
      · exact Or.inr ⟨hz, hre, h⟩
  have hLL_RL : LL.card + RL.card = m := by
    have hd : Disjoint LL RL := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hd, ← hIn_card]
    congr 1; ext z; simp only [LL, RL, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _, h2⟩ | ⟨h, _, h2⟩) <;> exact ⟨h, h2⟩
    · rintro ⟨hz, hns⟩
      rcases lt_or_gt_of_ne (hno_on_re z hz) with h | h
      · exact Or.inl ⟨hz, h, hns⟩
      · exact Or.inr ⟨hz, h, hns⟩
  -- Pull back by `rot⁻¹`!
  have hperp_h : geodesicAngle (h₁ * ↑(Matrix.SpecialLinearGroup.dilation t₀))
      (h₂ * ↑(Matrix.SpecialLinearGroup.dilation 0)) = π / 2 := by
    dsimp only [h₂]
    rw [Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one]
    conv_lhs => arg 1; rw [← mul_one (h₁ * ↑(Matrix.SpecialLinearGroup.dilation t₀))]
    rw [geodesicAngle_mul _ _ _ (by
        rw [geodesicLine_zero, geodesicLine_zero, one_smul, UpperHalfPlane.pslMk_smul,
          rotation_smul_I]),
      geodesicAngle_one_rotation (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])]
    rw [abs_of_pos (by positivity)]; ring
  have hx_h : geodesicLine h₁ t₀ = geodesicLine h₂ 0 := by
    dsimp only [h₂]
    rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
      ← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]
  set x0_pt : ℍ := geodesicLine h₁ t₀
  rcases le_total LL.card LR.card with hle | hge
  · -- `LR` and `RL` each have `≥ S.card / 4`! Swap `h₂` with `h₂ * pslS`!
    have hLR_ge : S.card / 4 ≤ LR.card := by omega
    have hRL_ge : S.card / 4 ≤ RL.card := by omega
    refine ⟨rot⁻¹ * h₁, rot⁻¹ * (h₂ * TauCeti.pslS), t₀, 0, rot⁻¹ • x0_pt,
      LR.image (rot⁻¹ • ·), RL.image (rot⁻¹ • ·), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← smul_geodesicLine]
    · rw [← smul_geodesicLine, geodesicLine_mul_pslS, neg_zero, ← hx_h]
    · rw [mul_assoc, mul_assoc, geodesicAngle_mul _ _ _ (by
          rw [geodesicLine_mul_dilation, add_zero, Matrix.SpecialLinearGroup.dilation_zero,
            QuotientGroup.mk_one, mul_one, geodesicLine_mul_pslS, neg_zero]
          exact hx_h),
        Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one]
      have h1 : geodesicAngle (h₁ * ↑(Matrix.SpecialLinearGroup.dilation t₀))
          (h₂ * TauCeti.pslS) = π - geodesicAngle (h₁ * ↑(Matrix.SpecialLinearGroup.dilation t₀))
            h₂ := by
        rw [geodesicAngle_comm, geodesicAngle_mul_pslS_left, geodesicAngle_comm]
      rw [h1]
      have h2 := hperp_h
      rw [Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one] at h2
      linarith
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hS'_sub (Finset.mem_filter.mp hw).1) with ⟨z₀, hz₀, rfl⟩
      simpa using hz₀
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hS'_sub (Finset.mem_filter.mp hw).1) with ⟨z₀, hz₀, rfl⟩
      simpa using hz₀
    · rw [Finset.card_image_of_injective _ (MulAction.injective rot⁻¹)]; exact hLR_ge
    · rw [Finset.card_image_of_injective _ (MulAction.injective rot⁻¹)]; exact hRL_ge
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have ⟨_, hre, hns⟩ := Finset.mem_filter.mp hw
      rw [← smul_leftHalfPlane rot⁻¹, ← smul_leftHalfPlane rot⁻¹,
        Set.smul_mem_smul_set_iff, Set.smul_mem_smul_set_iff, leftHalfPlane_mul_pslS,
        mem_leftHalfPlane_vertTranslate_iff, mem_rightHalfPlane_perpCircle_iff, hexp2t0]
      exact ⟨hre, hns⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      have ⟨_, hre, hns⟩ := Finset.mem_filter.mp hu
      rw [← smul_rightHalfPlane rot⁻¹, ← smul_rightHalfPlane rot⁻¹,
        Set.smul_mem_smul_set_iff, Set.smul_mem_smul_set_iff, rightHalfPlane_mul_pslS,
        mem_rightHalfPlane_vertTranslate_iff, mem_leftHalfPlane_perpCircle_iff, hexp2t0]
      exact ⟨hre, hns⟩
  · -- `LL` and `RR` each have `≥ S.card / 4`!
    have hLL_ge : S.card / 4 ≤ LL.card := by omega
    have hRR_ge : S.card / 4 ≤ RR.card := by omega
    refine ⟨rot⁻¹ * h₁, rot⁻¹ * h₂, t₀, 0, rot⁻¹ • x0_pt,
      LL.image (rot⁻¹ • ·), RR.image (rot⁻¹ • ·), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← smul_geodesicLine]
    · rw [← smul_geodesicLine, ← hx_h]
    · rw [mul_assoc, mul_assoc, geodesicAngle_mul _ _ _ (by
        rw [geodesicLine_mul_dilation, add_zero, Matrix.SpecialLinearGroup.dilation_zero,
          QuotientGroup.mk_one, mul_one]
        exact hx_h)]
      exact hperp_h
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hS'_sub (Finset.mem_filter.mp hw).1) with ⟨z₀, hz₀, rfl⟩
      simpa using hz₀
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hS'_sub (Finset.mem_filter.mp hw).1) with ⟨z₀, hz₀, rfl⟩
      simpa using hz₀
    · rw [Finset.card_image_of_injective _ (MulAction.injective rot⁻¹)]; exact hLL_ge
    · rw [Finset.card_image_of_injective _ (MulAction.injective rot⁻¹)]; exact hRR_ge
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have ⟨_, hre, hns⟩ := Finset.mem_filter.mp hw
      rw [← smul_leftHalfPlane rot⁻¹, ← smul_leftHalfPlane rot⁻¹,
        Set.smul_mem_smul_set_iff, Set.smul_mem_smul_set_iff,
        mem_leftHalfPlane_vertTranslate_iff, mem_leftHalfPlane_perpCircle_iff, hexp2t0]
      exact ⟨hre, hns⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      have ⟨_, hre, hns⟩ := Finset.mem_filter.mp hu
      rw [← smul_rightHalfPlane rot⁻¹, ← smul_rightHalfPlane rot⁻¹,
        Set.smul_mem_smul_set_iff, Set.smul_mem_smul_set_iff,
        mem_rightHalfPlane_vertTranslate_iff, mem_rightHalfPlane_perpCircle_iff, hexp2t0]
      exact ⟨hre, hns⟩

/-! ### 2. Theorem 6 (`thm:complete-angles`): Angular Resolution of `K_n` -/

/-- If `dist x v > 2` and `dist x q ≤ 1`, then the angle `∠ v x q` is bounded by
`(π / 2) * (sinh 1 / sinh (dist x v - 1))`. -/
private theorem angle_le_of_dist_gt_two {v x q : ℍ}
    (hvx : 2 < dist x v) (hxq : dist x q ≤ 1) :
    interiorAngle v x q ≤ (π / 2) * (Real.sinh 1 / Real.sinh (dist x v - 1)) := by
  have hvx_ne : v ≠ x := fun h ↦ by rw [h, dist_self] at hvx; linarith
  have hvq_ge : dist x v - 1 ≤ dist v q := by
    have := dist_triangle x q v
    rw [dist_comm q v] at this; linarith
  have hvq_gt1 : 1 < dist v q := by linarith
  have hvq_ne : v ≠ q := fun h ↦ by rw [h, dist_self] at hvq_gt1; linarith
  set g := geodesicBetween v x
  by_cases hq_on : q ∈ Set.range (geodesicLine g)
  · rcases hq_on with ⟨t, rfl⟩
    have ht_pos : 0 < t := by
      have hdist_x : dist (geodesicLine g t) x = |t - dist v x| := by
        conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist v x]
        rw [dist_geodesicLine]
      rw [dist_comm] at hxq
      rw [hdist_x, abs_le, dist_comm v x] at hxq
      linarith
    have hgb : geodesicBetween v (geodesicLine g t) = g := by
      have h := geodesicBetween_geodesicLine_of_lt g ht_pos
      rw [geodesicLine_geodesicBetween_zero, Matrix.SpecialLinearGroup.dilation_zero,
        QuotientGroup.mk_one, mul_one] at h
      exact h
    have hang0 : interiorAngle v x (geodesicLine g t) = 0 := by
      simp only [interiorAngle_def, g, hgb, geodesicAngle_self]
    rw [hang0]
    have hsh1 : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.mpr zero_le_one
    have hsh2 : 0 ≤ Real.sinh (dist x v - 1) := Real.sinh_nonneg_iff.mpr (by linarith)
    positivity
  · obtain ⟨tH, hinf_H, hmin_H, hperp_H⟩ := exists_foot_geodesicLine g q
    set H := geodesicLine g tH
    have hd_qH : dist q H ≤ 1 := by
      calc dist q H = Metric.infDist q (Set.range (geodesicLine g)) := hinf_H.symm
        _ ≤ dist q x := Metric.infDist_le_dist_of_mem
          (mem_range_geodesicLine_geodesicBetween_right v x)
        _ ≤ 1 := by rw [dist_comm]; exact hxq
    have htH_pos : 0 < tH := by
      have hdist_Hx : dist H x ≤ 2 := by
        linarith [dist_triangle H q x, dist_comm H q, dist_comm q x]
      have heq_d : dist H x = |tH - dist v x| := by
        conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist v x]
        rw [dist_geodesicLine]
      rw [heq_d, abs_le, dist_comm v x] at hdist_Hx
      linarith
    have hgb_H : geodesicBetween v H = g := by
      have h := geodesicBetween_geodesicLine_of_lt g htH_pos
      rw [geodesicLine_geodesicBetween_zero, Matrix.SpecialLinearGroup.dilation_zero,
        QuotientGroup.mk_one, mul_one] at h
      exact h
    have h90 : interiorAngle H v q = π / 2 := by
      have h := hperp_H hq_on 0 htH_pos.ne
      rw [geodesicLine_geodesicBetween_zero, interiorAngle_comm] at h
      exact h
    have hnc : NonCollinearH v q H := by
      have hH_ne_v : H ≠ v := fun heq ↦ htH_pos.ne' (geodesicLine_injective g
        (heq.trans (geodesicLine_geodesicBetween_zero v x).symm))
      have h1 : NonCollinearH v H q := by
        refine nonCollinearH_mk hH_ne_v.symm fun hmem ↦ hq_on ?_
        have heq_l := range_geodesicLine_eq_of_mem hH_ne_v.symm
          (mem_range_geodesicLine_geodesicBetween_left v H)
          (mem_range_geodesicLine_geodesicBetween_right v H)
          (mem_range_geodesicLine_geodesicBetween_left v x) ⟨tH, rfl⟩
        exact heq_l ▸ hmem
      exact h1.swap_right
    have hrt : IsRightTriangleH v q H := isRightTriangleH_mk hnc h90
    have hang_eq : interiorAngle v x q = interiorAngle v H q := by
      simp only [interiorAngle_def, g, hgb_H]
    rw [hang_eq, interiorAngle_comm]
    have hsin := sin_angle_right_triangle hrt.swap
    have hlt_pi2 : interiorAngle v q H < π / 2 := hrt.swap.angle_lt_pi_div_two
    have hjordan : (2 / π) * interiorAngle v q H ≤ Real.sin (interiorAngle v q H) :=
      Real.mul_le_sin (interiorAngle_nonneg _ _ _) hlt_pi2.le
    rw [hsin, dist_comm H q, dist_comm q v] at hjordan
    have hsh_num : Real.sinh (dist q H) ≤ Real.sinh 1 := Real.sinh_le_sinh.mpr hd_qH
    have hsh_den : Real.sinh (dist x v - 1) ≤ Real.sinh (dist v q) :=
      Real.sinh_le_sinh.mpr hvq_ge
    have hsh_den_pos : 0 < Real.sinh (dist x v - 1) := Real.sinh_pos_iff.mpr (by linarith)
    have hdiv : Real.sinh (dist q H) / Real.sinh (dist v q) ≤
        Real.sinh 1 / Real.sinh (dist x v - 1) :=
      div_le_div₀ (Real.sinh_nonneg_iff.mpr zero_le_one) hsh_num hsh_den_pos hsh_den
    have hmul := mul_le_mul_of_nonneg_left (hjordan.trans hdiv) (by positivity : 0 ≤ π / 2)
    have hcancel : (π / 2) * ((2 / π) * interiorAngle v q H) = interiorAngle v q H := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- Angle pigeonhole at a hyperbolic vertex `v`: if `m ≥ 2` rays from `v` all make angle `≤ α`
with a reference ray `v → x`, then some pair of distinct rays makes angle `≤ 2 * α / (m - 1)`. -/
private theorem pigeonhole_angles {α : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {v x : ℍ} (hvx : v ≠ x) {f : Fin m → ℍ} (hf : ∀ i, v ≠ f i)
    (hbd : ∀ i, interiorAngle v x (f i) ≤ α) :
    ∃ i j : Fin m, i ≠ j ∧ interiorAngle v (f i) (f j) ≤ 2 * α / ((m : ℝ) - 1) := by
  set k : PSL(2, ℝ) := (geodesicBetween v x)⁻¹
  have hkv : k • v = UpperHalfPlane.I := inv_geodesicBetween_smul_left v x
  have hkx : k • x = geodesicLine 1 (dist v x) := inv_geodesicBetween_smul_right v x
  have hgb_kx : geodesicBetween UpperHalfPlane.I (k • x) = 1 := by
    rw [hkx]; exact geodesicBetween_I_geodesicLine_one (dist_pos.mpr hvx)
  let u : Fin m → ℂ := fun i ↦
    (‖velocity (geodesicBetween UpperHalfPlane.I (k • f i)) 0‖⁻¹ : ℝ) •
      velocity (geodesicBetween UpperHalfPlane.I (k • f i)) 0
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    simp [u, velocity_ne_zero]
  let φ : Fin m → ℝ := fun i ↦ (u i * (-Complex.I)).arg
  have hu_exp : ∀ i, u i = Complex.exp ((φ i : ℂ) * Complex.I) * Complex.I := fun i ↦ by
    have hnorm1 : ‖u i * (-Complex.I)‖ = 1 := by simp [hu_norm i]
    have h := (Complex.norm_mul_exp_arg_mul_I (u i * (-Complex.I))).symm
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    calc u i = (u i * (-Complex.I)) * Complex.I := by simp [mul_assoc]
      _ = Complex.exp ((φ i : ℂ) * Complex.I) * Complex.I := by rw [← h]
  have hphi_abs : ∀ i, |φ i| ≤ α := fun i ↦ by
    have hang_eq : interiorAngle v x (f i) = InnerProductGeometry.angle Complex.I (u i) := by
      rw [← interiorAngle_smul k hvx (hf i), hkv, interiorAngle_def, geodesicAngle_def,
        hgb_kx, velocity_one]
      have hv0 : 0 < ‖velocity (geodesicBetween UpperHalfPlane.I (k • f i)) 0‖ :=
        norm_pos_iff.mpr (velocity_ne_zero _ 0)
      dsimp only [u]
      rw [InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hv0)]
      simp only [Real.exp_zero, Complex.ofReal_one, mul_one]
    have hinner : InnerProductGeometry.angle Complex.I (u i) = |φ i| := by
      rw [InnerProductGeometry.angle, Complex.norm_I, hu_norm i, mul_one, div_one, Complex.inner,
        Complex.conj_I]
      have hre : (u i * (-Complex.I)).re = Real.cos (φ i) := by
        have h := congrArg Complex.re (hu_exp i)
        have h1 : u i * (-Complex.I) = Complex.exp ((φ i : ℂ) * Complex.I) := by
          rw [hu_exp i]; simp [mul_assoc]
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [hre, ← Real.cos_abs (φ i)]
      exact Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)
    rw [← hinner, ← hang_eq]
    exact hbd i
  have hang_le_diff : ∀ i j : Fin m, interiorAngle v (f i) (f j) ≤ |φ j - φ i| := fun i j ↦ by
    have hang_eq : interiorAngle v (f i) (f j) = InnerProductGeometry.angle (u i) (u j) := by
      rw [← interiorAngle_smul k (hf i) (hf j), hkv, interiorAngle_def, geodesicAngle_def]
      dsimp only [u]
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0))),
        InnerProductGeometry.angle_smul_right_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))]
    rw [hang_eq, InnerProductGeometry.angle, hu_norm i, hu_norm j, mul_one, div_one, Complex.inner]
    have hre : (u j * starRingEnd ℂ (u i)).re = Real.cos (φ j - φ i) := by
      rw [hu_exp i, hu_exp j, map_mul, Complex.conj_I, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      have hsimp : Complex.exp ((φ j : ℂ) * Complex.I) * Complex.I *
          (Complex.exp ((φ i : ℂ) * -Complex.I) * -Complex.I) =
          Complex.exp (((φ j - φ i : ℝ) : ℂ) * Complex.I) := by
        calc Complex.exp ((φ j : ℂ) * Complex.I) * Complex.I *
              (Complex.exp ((φ i : ℂ) * -Complex.I) * -Complex.I)
            = (Complex.exp ((φ j : ℂ) * Complex.I) * Complex.exp ((φ i : ℂ) * -Complex.I)) *
                (Complex.I * -Complex.I) := by ring
          _ = Complex.exp ((φ j : ℂ) * Complex.I + (φ i : ℂ) * -Complex.I) * 1 := by
              rw [← Complex.exp_add]; simp
          _ = Complex.exp (((φ j - φ i : ℝ) : ℂ) * Complex.I) := by
              rw [mul_one]; congr 1; push_cast; ring
      rw [hsimp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [hre]
    by_cases hpi : |φ j - φ i| ≤ π
    · rw [← Real.cos_abs (φ j - φ i), Real.arccos_cos (abs_nonneg _) hpi]
    · push Not at hpi
      exact (Real.arccos_le_pi _).trans hpi.le
  -- Sort `φ` via `Tuple.sort φ` and find a consecutive gap `≤ 2 * α / (m - 1)`!
  let σ : Equiv.Perm (Fin m) := Tuple.sort φ
  have hmono : Monotone (φ ∘ σ) := Tuple.monotone_sort φ
  have hsum : ∑ r : Fin (m - 1), (φ (σ ⟨r.val + 1, by omega⟩) - φ (σ ⟨r.val, by omega⟩)) =
      φ (σ ⟨m - 1, by omega⟩) - φ (σ ⟨0, by omega⟩) := by
    have htel : ∀ k : ℕ, (hk : k < m) →
        ∑ r : Fin k, (φ (σ ⟨r.val + 1, by omega⟩) - φ (σ ⟨r.val, by omega⟩)) =
          φ (σ ⟨k, hk⟩) - φ (σ ⟨0, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    exact htel (m - 1) (by omega)
  have hsum_le : ∑ r : Fin (m - 1), (φ (σ ⟨r.val + 1, by omega⟩) - φ (σ ⟨r.val, by omega⟩)) ≤
      2 * α := by
    rw [hsum]
    have hhi := (abs_le.mp (hphi_abs (σ ⟨m - 1, by omega⟩))).2
    have hlo := (abs_le.mp (hphi_abs (σ ⟨0, by omega⟩))).1
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨r, -, hr_le⟩ : ∃ r ∈ (Finset.univ : Finset (Fin (m - 1))),
      φ (σ ⟨r.val + 1, by omega⟩) - φ (σ ⟨r.val, by omega⟩) ≤ 2 * α / ((m : ℝ) - 1) := by
    by_contra hall; push Not at hall
    have hgt : ∑ _r : Fin (m - 1), (2 * α / ((m : ℝ) - 1)) <
        ∑ r : Fin (m - 1), (φ (σ ⟨r.val + 1, by omega⟩) - φ (σ ⟨r.val, by omega⟩)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun r hr ↦ hall r hr
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast, mul_div_cancel₀ _ hm1_pos.ne'] at hgt
    linarith
  refine ⟨σ ⟨r.val, by omega⟩, σ ⟨r.val + 1, by omega⟩, ?_, ?_⟩
  · intro heq
    have := σ.injective heq
    simp only [Fin.mk.injEq] at this; omega
  · have hnn : 0 ≤ φ (σ ⟨r.val + 1, by omega⟩) - φ (σ ⟨r.val, by omega⟩) :=
      sub_nonneg.mpr (hmono (show (⟨r.val, by omega⟩ : Fin m) ≤ ⟨r.val + 1, by omega⟩ by
        simp [Fin.le_def]))
    exact (hang_le_diff _ _).trans (by rw [abs_of_nonneg hnn]; exact hr_le)

/-- **Theorem 6 (`thm:complete-angles`, `main.tex:289-300`)**: For every constant `c > 0`, there
exists `C > 0` such that every hyperbolic drawing of the complete graph `K_n` (`n ≥ 3`) with
vertex-vertex resolution at least `c` has angular resolution at most `C / n ^ 2`. -/
theorem theorem_complete_angles {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℍ),
      Function.Injective p →
      c ≤ vertexVertexResolution p →
      angularResolution (SimpleGraph.completeGraph (Fin n)) p ≤ C / (n : ℝ) ^ 2 := by
  classical
  set s := Real.sinh (c / 6)
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  set K : ℝ := s ^ 2 * Real.exp (-c / 3)
  have hK_pos : 0 < K := by positivity
  -- Pick `C` large enough to handle BOTH the `R ≤ 2` / small-`n` cases AND the asymptotic bound!
  set C0 : ℝ := 192 * π * Real.sinh 1 * Real.exp 1 / K
  set Csmall : ℝ := max (64 * π) (π * (4 * Real.exp 2 / K) ^ 2)
  set C : ℝ := max C0 Csmall
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 64 * π)
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C, hC_pos, fun n hn p hp_inj hvv ↦ ?_⟩
  by_cases hn8 : n < 8
  · -- Small `n` (`3 ≤ n < 8`): `angularResolution ≤ π ≤ 64 * π / n² ≤ C / n²`!
    have h0 : ∃ v u₁ u₂ : Fin n,
        (SimpleGraph.completeGraph (Fin n)).Adj v u₁ ∧
        (SimpleGraph.completeGraph (Fin n)).Adj v u₂ ∧ u₁ ≠ u₂ :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    have hle_pi : angularResolution (SimpleGraph.completeGraph (Fin n)) p ≤ π := by
      rcases h0 with ⟨v, u₁, u₂, h1, h2, hne⟩
      exact (angularResolution_le h1 h2 hne).trans (interiorAngle_le_pi _ _ _)
    have hn_le : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h1 : π ≤ 64 * π / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ hn_pos]
      have hn_sq : (n : ℝ) ^ 2 ≤ 64 := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      nlinarith [Real.pi_pos]
    have h2 : 64 * π / (n : ℝ) ^ 2 ≤ C / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hn_pos.le
    exact hle_pi.trans (h1.trans h2)
  push Not at hn8
  -- Partition `S = range p` via two perpendicular halving lines!
  set S : Finset ℍ := Finset.univ.image p
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨g₁, g₂, t₁, t₂, x, Q₁, Q₂, hx1, hx2, hperp, hQ1_sub, hQ2_sub,
    hQ1_card, hQ2_card, hQ1_quad, hQ2_quad⟩ := exists_perp_halving_lines (by omega : 4 ≤ S.card)
  rw [hS_card] at hQ1_card hQ2_card
  have hQ1_ge2 : 2 ≤ Q₁.card := by omega
  have hQ2_ge2 : 2 ≤ Q₂.card := by omega
  have hQ1_ne : Q₁.Nonempty := Finset.card_pos.mp (by omega)
  -- Pick a farthest point `v ∈ Q₁` from `x` (`R = dist x v`)!
  obtain ⟨v, hv_Q1, hv_max⟩ := Q₁.exists_max_image (fun z ↦ dist x z) hQ1_ne
  set R : ℝ := dist x v
  have hR_nonneg : 0 ≤ R := dist_nonneg
  -- `Q₁` is `c`-separated (from `c ≤ vertexVertexResolution p`) and lies in `closedBall x R`!
  have hsep_Q1 : ∀ a ∈ Q₁, ∀ b ∈ Q₁, a ≠ b → c ≤ dist a b := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (hQ1_sub ha) with ⟨ia, -, rfl⟩
    rcases Finset.mem_image.mp (hQ1_sub hb) with ⟨ib, -, rfl⟩
    have hne : ia ≠ ib := fun h ↦ hab (congrArg p h)
    exact hvv.trans (vertexVertexResolution_le p hne)
  have hpack := card_mul_sinh_sq_le_exp_of_subset_closedBall hR_nonneg hc
    (fun z hz ↦ Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hv_max z hz)) hsep_Q1
  -- From `hpack`: `2 * Q₁.card * K ≤ exp R`!
  have hexpR_ge : 2 * (Q₁.card : ℝ) * K ≤ Real.exp R := by
    have h1 : Real.exp (R + c / 3) = Real.exp R * Real.exp (c / 3) := Real.exp_add R (c / 3)
    rw [h1] at hpack
    have h2 := mul_le_mul_of_nonneg_right hpack (Real.exp_pos (-c / 3)).le
    have hcancel : Real.exp R * Real.exp (c / 3) / 2 * Real.exp (-c / 3) = Real.exp R / 2 := by
      have : Real.exp (c / 3) * Real.exp (-c / 3) = 1 := by
        rw [← Real.exp_add, show c / 3 + -c / 3 = 0 by ring, Real.exp_zero]
      calc Real.exp R * Real.exp (c / 3) / 2 * Real.exp (-c / 3)
          = Real.exp R * (Real.exp (c / 3) * Real.exp (-c / 3)) / 2 := by ring
        _ = Real.exp R / 2 := by rw [this, mul_one]
    rw [hcancel] at h2
    dsimp only [K, s] at h2 ⊢
    linarith
  -- Bound `(n : ℝ) / 8 ≤ (Q₁.card : ℝ)` and `(n : ℝ) / 12 ≤ (Q₂.card : ℝ) - 1` (since `n ≥ 8`)!
  have hQ1_real : (n : ℝ) / 8 ≤ (Q₁.card : ℝ) := by
    have hnat : n ≤ 8 * (n / 4) := by omega
    have hnat2 : n ≤ 8 * Q₁.card := hnat.trans (Nat.mul_le_mul_left 8 hQ1_card)
    have hreal : (n : ℝ) ≤ 8 * (Q₁.card : ℝ) := by exact_mod_cast hnat2
    linarith
  have hQ2_real : (n : ℝ) / 12 ≤ (Q₂.card : ℝ) - 1 := by
    have hnat' : n ≤ 12 * (Q₂.card - 1) := by omega
    have hreal : (n : ℝ) ≤ 12 * ((Q₂.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat'
    rw [Nat.cast_sub (by omega : 1 ≤ Q₂.card), Nat.cast_one] at hreal
    linarith
  by_cases hR2 : R ≤ 2
  · -- Then `(n : ℝ) ≤ 4 * exp 2 / K`, so `π ≤ Csmall / n² ≤ C / n²`!
    have hn_le : (n : ℝ) ≤ 4 * Real.exp 2 / K := by
      have h1 : Real.exp R ≤ Real.exp 2 := Real.exp_le_exp.mpr hR2
      have h2 : (n : ℝ) / 4 * K ≤ Real.exp 2 := by nlinarith
      rw [le_div_iff₀ hK_pos]; linarith
    have h0 : ∃ v u₁ u₂ : Fin n,
        (SimpleGraph.completeGraph (Fin n)).Adj v u₁ ∧
        (SimpleGraph.completeGraph (Fin n)).Adj v u₂ ∧ u₁ ≠ u₂ :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    rcases h0 with ⟨v₀, u₁, u₂, h1, h2, hne⟩
    have hle_pi : angularResolution (SimpleGraph.completeGraph (Fin n)) p ≤ π :=
      (angularResolution_le h1 h2 hne).trans (interiorAngle_le_pi _ _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hbound : π ≤ Csmall / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ hn_pos]
      have hsq : (n : ℝ) ^ 2 ≤ (4 * Real.exp 2 / K) ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]) hn_le
      have hle_cs : π * (4 * Real.exp 2 / K) ^ 2 ≤ Csmall := le_max_right _ _
      nlinarith [Real.pi_pos]
    exact hle_pi.trans (hbound.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le))
  · push Not at hR2
    -- `R > 2`: apply Lemma 9 (`lemma_quadrants`) + `angle_le_of_dist_gt_two` + `pigeonhole_angles`!
    have hr0_lt1 : Real.log (1 + Real.sqrt 2) < 1 := by
      have hpos : 0 < 1 + Real.sqrt 2 := by positivity
      rw [Real.log_lt_iff_lt_exp hpos]
      have hsqrt2 : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have he1 : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      linarith
    set α : ℝ := (π / 2) * (Real.sinh 1 / Real.sinh (R - 1))
    -- Index `Q₂` by `Fin Q₂.card` via `Fintype.equivFinOfCardEq`!
    let eQ2 : Fin Q₂.card ≃ {w // w ∈ Q₂} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Q₂)).symm
    let f : Fin Q₂.card → ℍ := fun i ↦ (eQ2 i).1
    have hf_mem : ∀ i, f i ∈ Q₂ := fun i ↦ (eQ2 i).2
    have hf_inj : Function.Injective f := fun i j hij ↦
      eQ2.injective (Subtype.ext hij)
    have hf_ne_v : ∀ i, v ≠ f i := fun i heq ↦ by
      have h1 := (hQ1_quad v hv_Q1).1
      have h2 := (hQ2_quad (f i) (hf_mem i)).1
      rw [← heq] at h2
      exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane g₁).symm h1 h2
    have hbd : ∀ i, interiorAngle v x (f i) ≤ α := fun i ↦ by
      have hquad : Metric.infDist x (geodesicSegment v (f i)) ≤ Real.log (1 + Real.sqrt 2) :=
        lemma_quadrants hx1 hx2 hperp (Or.inl ⟨subset_closure (hQ1_quad v hv_Q1).1,
          subset_closure (hQ1_quad v hv_Q1).2, subset_closure (hQ2_quad _ (hf_mem i)).1,
          subset_closure (hQ2_quad _ (hf_mem i)).2⟩)
      have hcomp : IsCompact (geodesicSegment v (f i)) := by
        have h1 : IsCompact (parabolaMap '' geodesicSegment v (f i)) := by
          rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
          exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
        exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
      obtain ⟨q, hq_seg, hq_eq⟩ := hcomp.exists_infDist_eq_dist
        ⟨v, left_mem_geodesicSegment v (f i)⟩ x
      have hxq : dist x q ≤ 1 := (hq_eq ▸ hquad).trans hr0_lt1.le
      have hq_ne_v : q ≠ v := fun heq ↦ by
        rw [heq] at hxq; linarith
      have hgb : geodesicBetween v q = geodesicBetween v (f i) := by
        rw [mem_geodesicSegment_iff] at hq_seg
        rcases hq_seg with ⟨s, ⟨hs0, _⟩, rfl⟩
        have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦
          hq_ne_v (by rw [← h0, geodesicLine_geodesicBetween_zero])
        have h := geodesicBetween_geodesicLine_of_lt (geodesicBetween v (f i)) hs_pos
        rw [geodesicLine_geodesicBetween_zero, Matrix.SpecialLinearGroup.dilation_zero,
          QuotientGroup.mk_one, mul_one] at h
        exact h
      have hang_eq : interiorAngle v x (f i) = interiorAngle v x q := by
        simp only [interiorAngle_def, hgb]
      rw [hang_eq]
      exact angle_le_of_dist_gt_two hR2 hxq
    have hvx_ne : v ≠ x := fun h ↦ by dsimp only [R] at hR2; rw [h, dist_self] at hR2; linarith
    obtain ⟨i, j, hij, hang_ij⟩ := pigeonhole_angles hQ2_ge2 hvx_ne hf_ne_v hbd
    -- Pull `v`, `f i`, `f j` back to indices in `Fin n`!
    rcases Finset.mem_image.mp (hQ1_sub hv_Q1) with ⟨iv, -, hiv⟩
    rcases Finset.mem_image.mp (hQ2_sub (hf_mem i)) with ⟨i1, -, hi1⟩
    rcases Finset.mem_image.mp (hQ2_sub (hf_mem j)) with ⟨i2, -, hi2⟩
    have hadj1 : (SimpleGraph.completeGraph (Fin n)).Adj iv i1 := fun h ↦
      hf_ne_v i (by rw [← hiv, ← hi1, h])
    have hadj2 : (SimpleGraph.completeGraph (Fin n)).Adj iv i2 := fun h ↦
      hf_ne_v j (by rw [← hiv, ← hi2, h])
    have hne12 : i1 ≠ i2 := fun h ↦ hij (hf_inj (by rw [← hi1, ← hi2, h]))
    have hres_le : angularResolution (SimpleGraph.completeGraph (Fin n)) p ≤
        2 * α / ((Q₂.card : ℝ) - 1) := by
      have h := angularResolution_le (G := SimpleGraph.completeGraph (Fin n)) (f := p)
        hadj1 hadj2 hne12
      rw [hiv, hi1, hi2] at h
      exact h.trans hang_ij
    -- Bound `sinh (R - 1) ≥ exp (R - 1) / 4 = exp R / (4 * exp 1)` (since `R - 1 > 1`)!
    have hsh_ge : Real.exp R / (4 * Real.exp 1) ≤ Real.sinh (R - 1) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(R - 1)) ≤ Real.exp (R - 1) / 2 := by
        have he2 : (2 : ℝ) ≤ Real.exp (2 * (R - 1)) := by
          linarith [Real.add_one_le_exp (2 * (R - 1))]
        have hmul := mul_le_mul_of_nonneg_right he2 (Real.exp_pos (-(R - 1))).le
        have hsimp : Real.exp (2 * (R - 1)) * Real.exp (-(R - 1)) = Real.exp (R - 1) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsimp] at hmul; linarith
      have hexp_sub : Real.exp (R - 1) = Real.exp R / Real.exp 1 := Real.exp_sub R 1
      rw [hexp_sub] at h1 ⊢
      have h4 : Real.exp R / Real.exp 1 / 4 = Real.exp R / (4 * Real.exp 1) := by ring
      linarith
    have hsh_ge_n : (n : ℝ) * K / (16 * Real.exp 1) ≤ Real.sinh (R - 1) := by
      have h1 : (n : ℝ) * K / 4 ≤ Real.exp R := by nlinarith
      have h2 : (n : ℝ) * K / (16 * Real.exp 1) ≤ Real.exp R / (4 * Real.exp 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.exp_pos 1]
      exact h2.trans hsh_ge
    have hfinal : 2 * α / ((Q₂.card : ℝ) - 1) ≤ C0 / (n : ℝ) ^ 2 := by
      dsimp only [α, C0]
      have hsh_pos : 0 < Real.sinh (R - 1) := Real.sinh_pos_iff.mpr (by linarith)
      have hQ2_pos : 0 < (Q₂.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Q₂.card : ℝ) := by exact_mod_cast hQ2_ge2
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : 2 * ((π / 2) * (Real.sinh 1 / Real.sinh (R - 1))) / ((Q₂.card : ℝ) - 1) =
          π * Real.sinh 1 / (Real.sinh (R - 1) * ((Q₂.card : ℝ) - 1)) := by
        field_simp [hsh_pos.ne', hQ2_pos.ne']
      rw [h1]
      have hden_ge : (n : ℝ) ^ 2 * K / (192 * Real.exp 1) ≤
          Real.sinh (R - 1) * ((Q₂.card : ℝ) - 1) := by
        have hmul := mul_le_mul hsh_ge_n hQ2_real (by positivity) hsh_pos.le
        calc (n : ℝ) ^ 2 * K / (192 * Real.exp 1)
            = ((n : ℝ) * K / (16 * Real.exp 1)) * ((n : ℝ) / 12) := by ring
          _ ≤ Real.sinh (R - 1) * ((Q₂.card : ℝ) - 1) := hmul
      have h2 : π * Real.sinh 1 / (Real.sinh (R - 1) * ((Q₂.card : ℝ) - 1)) ≤
          π * Real.sinh 1 / ((n : ℝ) ^ 2 * K / (192 * Real.exp 1)) :=
        div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (Real.sinh_nonneg_iff.mpr zero_le_one))
          (by positivity) hden_ge
      have h3 : π * Real.sinh 1 / ((n : ℝ) ^ 2 * K / (192 * Real.exp 1)) =
          192 * π * Real.sinh 1 * Real.exp 1 / K / (n : ℝ) ^ 2 := by
        field_simp [hK_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne']
      exact h2.trans (le_of_eq h3)
    exact hres_le.trans (hfinal.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))


end Papers.arxiv_2108_07441
