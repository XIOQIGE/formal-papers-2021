module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10417.Functionals
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of the Subdifferential `∂W_β` (`Remark \ref{Rem.W_bt}`)

This module characterizes the subdifferential `∂W_β` of the weighted Dirichlet energy
`W_β` on `H = L²(-L, L)` from Section 2 (`Remark \ref{Rem.W_bt}`) of Shodai Kubota,
*Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
(`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.mem_subdifferential_wBeta_iff`: characterization of `∂W_β` via
  `β ∂_x θ ∈ H¹₀(-L, L)` and `θ^* = -∂_x(β ∂_x θ)` (`Remark \ref{Rem.W_bt}`).

## Source correspondence

* `main.tex`:
  * `Remark \ref{Rem.W_bt}`: `mem_subdifferential_wBeta_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

private lemma mem_subdifferential_wBeta_of_exists {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ θStar : HSpace L)
    (u flux : VSpace L) (hu_val : TauCeti.W1p.value u = θ) (hflux_v0 : flux ∈ V0Space L)
    (hflux_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value flux x = TauCeti.W1p.value β x * TauCeti.W1p.gradient u x)
    (hθStar : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      θStar x = -TauCeti.W1p.gradient flux x) :
    θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β) θ := by
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  refine (TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).2
    ⟨wBeta_ne_bot hcoeff _, ?_, fun y ↦ ?_⟩
  · rw [wBeta_eq_of_value_eq β hu_val]; exact EReal.coe_ne_top _
  by_cases hy : ∃ v : VSpace L, TauCeti.W1p.value v = y
  · obtain ⟨v, hv_val⟩ := hy
    rw [wBeta_eq_of_value_eq β hu_val, wBeta_eq_of_value_eq β hv_val, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff, inner_hSpace_eq_integral]
    have hibp_v :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL v hflux_v0
    have hibp_u :=
      integral_value_mul_gradient_eq_neg_of_mem_v0Space (p := 2) hL u hflux_v0
    have hpair_eq : ∫ x in Ioo (-L) L, (y - θ) x * θStar x =
        ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
            (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) := by
      have hint_v_gf : Integrable (fun x ↦
          TauCeti.W1p.value v x * TauCeti.W1p.gradient flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value v)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient flux))
      have hint_u_gf : Integrable (fun x ↦
          TauCeti.W1p.value u x * TauCeti.W1p.gradient flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient flux))
      have h1 : ∫ x in Ioo (-L) L, (y - θ) x * θStar x =
          -(∫ x in Ioo (-L) L, TauCeti.W1p.value v x * TauCeti.W1p.gradient flux x) +
          (∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient flux x) := by
        rw [neg_add_eq_sub, ← integral_sub hint_u_gf hint_v_gf]
        refine integral_congr_ae ?_
        filter_upwards [hθStar, Lp.coeFn_sub y θ] with x hx hsub
        have hvx : (y : ℝ → ℝ) x = (TauCeti.W1p.value v : ℝ → ℝ) x := by
          rw [← hv_val]; rfl
        have hux : (θ : ℝ → ℝ) x = (TauCeti.W1p.value u : ℝ → ℝ) x := by
          rw [← hu_val]; rfl
        rw [hsub, Pi.sub_apply, hvx, hux, hx]
        ring
      rw [h1, hibp_v, hibp_u, neg_neg, ← sub_eq_add_neg]
      have hint_gv_vf : Integrable (fun x ↦
          TauCeti.W1p.gradient v x * TauCeti.W1p.value flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient v)).integrable_mul (Lp.memLp (TauCeti.W1p.value flux))
      have hint_gu_vf : Integrable (fun x ↦
          TauCeti.W1p.gradient u x * TauCeti.W1p.value flux x)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.value flux))
      rw [← integral_sub hint_gv_vf hint_gu_vf]
      refine integral_congr_ae ?_
      filter_upwards [hflux_val] with x hfv
      rw [hfv]; ring
    rw [hpair_eq]
    have hgu_mem : MemLp (fun x ↦ TauCeti.W1p.gradient u x) 2 (volume.restrict (Ioo (-L) L)) :=
      Lp.memLp (TauCeti.W1p.gradient u)
    have hgv_mem : MemLp (fun x ↦ TauCeti.W1p.gradient v x) 2 (volume.restrict (Ioo (-L) L)) :=
      Lp.memLp (TauCeti.W1p.gradient v)
    have hbgu_mem : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hgu_mem
    have hbgv_mem : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient v x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs hgv_mem
    have hint_uu : Integrable (fun x ↦
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2))
        (volume.restrict (Ioo (-L) L)) :=
      ((hbgu_mem.integrable_mul hgu_mem).const_mul (1 / 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_vv : Integrable (fun x ↦
        (1 / 2 : ℝ) * (TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2))
        (volume.restrict (Ioo (-L) L)) :=
      ((hbgv_mem.integrable_mul hgv_mem).const_mul (1 / 2)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_uv : Integrable (fun x ↦
        TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
          (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x))
        (volume.restrict (Ioo (-L) L)) := by
      have hdiff_grad : MemLp (fun x ↦ TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) 2
          (volume.restrict (Ioo (-L) L)) :=
        hgv_mem.sub hgu_mem
      exact hbgu_mem.integrable_mul hdiff_grad
    rw [← MeasureTheory.integral_const_mul, ← integral_add hint_uu hint_uv]
    refine le_trans (integral_mono_ae (hint_uu.add hint_uv) hint_vv ?_) ?_
    · filter_upwards [hβ_ae] with x hx
      have hβ0 : 0 ≤ TauCeti.W1p.value β x := le_trans hβmin_pos.le hx.1
      have hsq : 0 ≤ (1 / 2 : ℝ) * TauCeti.W1p.value β x *
          (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) ^ 2 := by positivity
      linarith
    · rw [MeasureTheory.integral_const_mul]
  · rw [wBeta_eq_top_of_not_exists β hy]
    exact le_top

/-- **Characterization of `∂W_β` (`Remark \ref{Rem.W_bt}`)**: `[θ, θ*] ∈ ∂W_β` in `H × H` if and
only if `θ = u` in `H` for some `u ∈ H¹(-L, L)` and `β ∂_x u` admits a representative
`flux ∈ H¹₀(-L, L)` with `θ* = -∂_x(flux)` in `H`. -/
theorem mem_subdifferential_wBeta_iff {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (θ θStar : HSpace L) :
    θStar ∈ TauCeti.subdifferential (innerₗ (HSpace L)) (wBeta β) θ ↔
      ∃ (u : VSpace L) (flux : VSpace L),
        TauCeti.W1p.value u = θ ∧
        flux ∈ V0Space L ∧
        (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
          TauCeti.W1p.value flux x = TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) ∧
        (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
          θStar x = -TauCeti.W1p.gradient flux x) := by
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  constructor
  · intro hsub
    have hw_ne_top : wBeta β θ ≠ ⊤ := by
      intro htop
      have h0 := ((TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).1 hsub).2.2 (0 : HSpace L)
      rw [htop, wBeta_zero β, innerₗ_apply_apply, EReal.top_add_coe] at h0
      exact EReal.coe_ne_top 0 (top_le_iff.1 h0)
    have hex_u : ∃ u : VSpace L, TauCeti.W1p.value u = θ := by
      by_contra h
      exact hw_ne_top (wBeta_eq_top_of_not_exists β h)
    obtain ⟨u, hu_val⟩ := hex_u
    have hweak_id : ∀ φ : VSpace L,
        ∫ x in Ioo (-L) L, (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
          TauCeti.W1p.gradient φ x =
        ∫ x in Ioo (-L) L, θStar x * TauCeti.W1p.value φ x := by
      have hle_dir : ∀ (φ : VSpace L) (t : ℝ), 0 < t →
          ⟪θStar, (TauCeti.W1p.value φ : HSpace L)⟫_ℝ ≤
            (∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
            (t / 2) * ∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2 := by
        intro φ t ht
        let vφ : HSpace L := TauCeti.W1p.value φ
        have hint_uu : Integrable (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2)
            (volume.restrict (Ioo (-L) L)) :=
          ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
            (Lp.memLp (TauCeti.W1p.gradient u))).integrable_mul
              (Lp.memLp (TauCeti.W1p.gradient u))).congr
            (Eventually.of_forall fun x ↦ by dsimp; ring)
        have hint_uφ : Integrable (fun x ↦
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x)
            (volume.restrict (Ioo (-L) L)) :=
          (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
            (Lp.memLp (TauCeti.W1p.gradient u))).integrable_mul
              (Lp.memLp (TauCeti.W1p.gradient φ))
        have hint_φφ : Integrable (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2)
            (volume.restrict (Ioo (-L) L)) :=
          ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
            (Lp.memLp (TauCeti.W1p.gradient φ))).integrable_mul
              (Lp.memLp (TauCeti.W1p.gradient φ))).congr
            (Eventually.of_forall fun x ↦ by dsimp; ring)
        let vut : HSpace L := TauCeti.W1p.value (u + t • φ)
        have hsub_t :=
          ((TauCeti.mem_subdifferential_iff (innerₗ (HSpace L))).1 hsub).2.2 vut
        rw [wBeta_eq_of_value_eq β hu_val,
          wBeta_eq_of_value_eq β (rfl : TauCeti.W1p.value (u + t • φ) = vut),
          innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_t
        have hval_diff : vut - θ = t • vφ := by
          dsimp only [vut, vφ]
          rw [← hu_val, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
            ← TauCeti.W1p.valueL_apply, map_add, map_smul]
          change (TauCeti.W1p.valueL u : HSpace L) + t • (TauCeti.W1p.valueL φ : HSpace L) -
            (TauCeti.W1p.valueL u : HSpace L) = _
          exact add_sub_cancel_left _ _
        rw [hval_diff, real_inner_smul_left, real_inner_comm] at hsub_t
        have hgrad_c : (TauCeti.W1p.gradient (u + t • φ) : HSpace L) =
            (TauCeti.W1p.gradient u : HSpace L) + t • (TauCeti.W1p.gradient φ : HSpace L) := by
          rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul,
            TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
        have hint_exp : ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient (u + t • φ) x ^ 2 =
            (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2) +
            (2 * t) * (∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
            t ^ 2 * ∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2 := by
          calc ∫ x in Ioo (-L) L,
                TauCeti.W1p.value β x * TauCeti.W1p.gradient (u + t • φ) x ^ 2
              = ∫ x in Ioo (-L) L,
                  ((TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2 +
                    2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                      TauCeti.W1p.gradient φ x)) +
                    t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2)) := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u : HSpace L)
                    (t • (TauCeti.W1p.gradient φ : HSpace L)),
                  Lp.coeFn_smul t (TauCeti.W1p.gradient φ : HSpace L)] with x hadd hsm
                have hgx : TauCeti.W1p.gradient (u + t • φ) x =
                    TauCeti.W1p.gradient u x + t * TauCeti.W1p.gradient φ x := by
                  rw [hgrad_c, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
                rw [hgx]; ring
            _ = (∫ x in Ioo (-L) L,
                  (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2 +
                    2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                      TauCeti.W1p.gradient φ x))) +
                ∫ x in Ioo (-L) L,
                  t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) :=
                integral_add (hint_uu.add (hint_uφ.const_mul (2 * t))) (hint_φφ.const_mul (t ^ 2))
            _ = ((∫ x in Ioo (-L) L, TauCeti.W1p.value β x * TauCeti.W1p.gradient u x ^ 2) +
                  ∫ x in Ioo (-L) L,
                    2 * t * (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x *
                      TauCeti.W1p.gradient φ x)) +
                ∫ x in Ioo (-L) L,
                  t ^ 2 * (TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) := by
                rw [integral_add hint_uu (hint_uφ.const_mul (2 * t))]
            _ = _ := by
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        rw [hint_exp] at hsub_t
        have hmul : t * ⟪θStar, vφ⟫_ℝ ≤
            t * ((∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x) +
            (t / 2) * ∫ x in Ioo (-L) L,
              TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2) := by
          linarith
        exact le_of_mul_le_mul_left hmul ht
      intro φ
      let vφ : HSpace L := TauCeti.W1p.value φ
      have h1 := hle_dir φ
      have h2 := hle_dir (-φ)
      have hval_neg : (TauCeti.W1p.value (-φ) : HSpace L) = -vφ := by
        dsimp only [vφ]
        rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply]
        rfl
      have hgrad_neg : (TauCeti.W1p.gradient (-φ) : HSpace L) = -TauCeti.W1p.gradient φ := by
        rw [← TauCeti.W1p.gradientL_apply, map_neg, TauCeti.W1p.gradientL_apply]
      have hint_neg1 : ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient (-φ) x =
          -∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x := by
        rw [← MeasureTheory.integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient φ)] with x hx
        have hgx : TauCeti.W1p.gradient (-φ) x = -TauCeti.W1p.gradient φ x := by
          rw [hgrad_neg, hx]; rfl
        rw [hgx]; ring
      have hint_neg2 : ∫ x in Ioo (-L) L,
          TauCeti.W1p.value β x * TauCeti.W1p.gradient (-φ) x ^ 2 =
          ∫ x in Ioo (-L) L,
            TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient φ)] with x hx
        have hgx : TauCeti.W1p.gradient (-φ) x = -TauCeti.W1p.gradient φ x := by
          rw [hgrad_neg, hx]; rfl
        rw [hgx]; ring
      simp only [hval_neg, inner_neg_right, hint_neg1, hint_neg2] at h2
      set A := ⟪θStar, vφ⟫_ℝ
      set B := ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient φ x
      set Q := ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * TauCeti.W1p.gradient φ x ^ 2
      have hQ_nn : 0 ≤ Q := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hβ_ae] with x hx
        exact mul_nonneg (le_trans hβmin_pos.le hx.1) (sq_nonneg _)
      have hA_le_B : A ≤ B := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have ht_pos : 0 < 2 * ε / (Q + 1) := by positivity
        have ht1 := h1 (2 * ε / (Q + 1)) ht_pos
        have ht2 : (2 * ε / (Q + 1) / 2) * Q ≤ ε := by
          have h1' : 2 * ε / (Q + 1) / 2 = ε / (Q + 1) := by ring
          rw [h1', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hB_le_A : B ≤ A := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have ht_pos : 0 < 2 * ε / (Q + 1) := by positivity
        have ht1 := h2 (2 * ε / (Q + 1)) ht_pos
        have ht2 : (2 * ε / (Q + 1) / 2) * Q ≤ ε := by
          have h1' : 2 * ε / (Q + 1) / 2 = ε / (Q + 1) := by ring
          rw [h1', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hA_int : A = ∫ x in Ioo (-L) L, θStar x * TauCeti.W1p.value φ x :=
        inner_hSpace_eq_integral θStar vφ
      linarith
    have hw_mem : MemLp (fun x ↦ TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
        (Lp.memLp (TauCeti.W1p.gradient u))
    let w : HSpace L := toHSpace hw_mem
    have hibp_w : ∀ φ : VSpace L,
        ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
          ∫ x in Ioo (-L) L, θStar x * TauCeti.W1p.value φ x := by
      intro φ
      have h1 : ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
          ∫ x in Ioo (-L) L, (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x) *
            TauCeti.W1p.gradient φ x := by
        refine integral_congr_ae ?_
        filter_upwards [toHSpace_ae_eq hw_mem] with x hx
        rw [hx]
      rw [h1, hweak_id φ]
    obtain ⟨flux, hflux_val, hflux_grad, hflux_v0⟩ :=
      exists_vSpace_of_weak_ibp hL w θStar hibp_w
    refine ⟨u, flux, hu_val, hflux_v0, ?_, ?_⟩
    · filter_upwards [toHSpace_ae_eq hw_mem] with x hx
      rw [hflux_val]; exact hx
    · filter_upwards [Lp.coeFn_neg θStar] with x hx
      have hgx : TauCeti.W1p.gradient flux x = -θStar x := by
        rw [hflux_grad]; exact hx
      linarith
  · rintro ⟨u, flux, hu_val, hflux_v0, hflux_val, hθStar⟩
    exact mem_subdifferential_wBeta_of_exists hcoeff θ θStar u flux hu_val hflux_v0 hflux_val hθStar

end Papers.arxiv_2104_10417
