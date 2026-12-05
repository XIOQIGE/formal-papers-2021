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

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2104_10417.SobolevCalc

import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Compactness, Rellich--Kondrachov Embedding, and Weighted `L²` Convergence

This module establishes the compactness and strong convergence lemmas on `Ω = (-L, L)` needed in
the approximating scheme of Shodai Kubota, *Subdifferential decomposition of 1D-regularized total
variation with nonhomogeneous coefficients* (`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.exists_subseq_tendsto_toWeakSpace_hSpace`: weak sequential
  compactness of norm-bounded sequences in `HSpace L = L²(-L, L)`.
* `Papers.arxiv_2104_10417.exists_subseq_weak_vSpace_and_strong_hSpace`: weak sequential
  compactness of norm-bounded sequences in `VSpace L = H¹(-L, L)` paired with Rellich--Kondrachov
  strong convergence in `HSpace L = L²(-L, L)`.
* `Papers.arxiv_2104_10417.tendsto_gradient_of_weighted_norm_sq_tendsto`: strong `L²` gradient
  convergence from weak `L²` convergence and convergence of the `β`-weighted `L²` energy.

## Source correspondence

* `main.tex`:
  * Section 4 (`\eqref{claim4-05}`, `\eqref{claim4-07}`--`\eqref{claim4-10}`):
    `exists_subseq_weak_vSpace_and_strong_hSpace`, `exists_subseq_tendsto_toWeakSpace_hSpace`,
    `tendsto_gradient_of_weighted_norm_sq_tendsto`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Weak Sequential Compactness and Rellich--Kondrachov Embedding -/

section Compactness

/-- Local Poincaré `L²` bound on a subinterval `(a, b) ⊆ (-L, L)` for `v : VSpace L`:
`∫_{a}^{b} v(x)² dx ≤ 2 (b - a)² ∫_{a}^{b} v'(s)² ds + 2 (b - a)⁻¹ (∫_{a}^{b} v(y) dy)²`. -/
private lemma subinterval_sq_integral_le {L a b : ℝ} (hL : 0 < L) (hab : a < b)
    (ha : -L ≤ a) (hb : b ≤ L) (v : VSpace L) :
    ∫ x in Ioo a b, (TauCeti.W1p.value v x) ^ 2 ≤
      2 * (b - a) ^ 2 * (∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) +
      2 * (b - a)⁻¹ * (∫ y in Ioo a b, TauCeti.W1p.value v y) ^ 2 := by
  have hsub : Ioo a b ⊆ Ioo (-L) L := Ioo_subset_Ioo ha hb
  have hsub_icc : Ioo a b ⊆ Icc (-L) L := hsub.trans Ioo_subset_Icc_self
  have hba_pos : 0 < b - a := sub_pos.2 hab
  let rep : ℝ → ℝ := fun y ↦ if hy : y ∈ Ioo a b then contRep hL v ⟨y, hsub_icc hy⟩ else 0
  have hrep_of_mem : ∀ {y : ℝ} (hy : y ∈ Ioo a b), rep y = contRep hL v ⟨y, hsub_icc hy⟩ :=
    fun hy ↦ by simp only [rep, hy, ↓reduceDIte]
  have hval_rep : ∀ᵐ x ∂volume.restrict (Ioo a b), TauCeti.W1p.value v x = rep x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (neg_lt_self hL) v),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hrep_of_mem hxI]
    refine hx.trans ?_
    congr 1
    exact projIcc_of_mem _ (hsub_icc hxI)
  have hgrad_sq_int : IntegrableOn (fun s ↦ (TauCeti.W1p.gradient v s) ^ 2) (Ioo a b) volume := by
    have hfull : IntegrableOn (fun s ↦ (TauCeti.W1p.gradient v s) ^ 2) (Ioo (-L) L) volume :=
      ((Lp.memLp (TauCeti.W1p.gradient v)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient v))).congr (ae_of_all _ fun s ↦ by simp [sq])
    exact hfull.mono_set hsub
  have hval_int : IntegrableOn (fun y ↦ TauCeti.W1p.value v y) (Ioo a b) volume :=
    ((Lp.memLp (TauCeti.W1p.value v)).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable
      (by norm_num)
  have hval_sq_int : IntegrableOn (fun y ↦ (TauCeti.W1p.value v y) ^ 2) (Ioo a b) volume := by
    have hfull : IntegrableOn (fun y ↦ (TauCeti.W1p.value v y) ^ 2) (Ioo (-L) L) volume :=
      ((Lp.memLp (TauCeti.W1p.value v)).integrable_mul
        (Lp.memLp (TauCeti.W1p.value v))).congr (ae_of_all _ fun y ↦ by simp [sq])
    exact hfull.mono_set hsub
  set m : ℝ := (b - a)⁻¹ * ∫ y in Ioo a b, TauCeti.W1p.value v y
  have hpt : ∀ x ∈ Ioo a b, (rep x - m) ^ 2 ≤
      (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 := by
    intro x hx
    have hdiff_y : ∀ y ∈ Ioo a b,
        (rep x - rep y) ^ 2 ≤ (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 := by
      intro y hy
      have hrep_diff : rep x - rep y = ∫ s in y..x, TauCeti.W1p.gradient v s := by
        rw [hrep_of_mem hx, hrep_of_mem hy]
        exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (neg_lt_self hL) v
          ⟨y, hsub_icc hy⟩ ⟨x, hsub_icc hx⟩).symm
      have hrep_diff_sq : (rep x - rep y) ^ 2 ≤
          (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 := by
        have hint_g : IntegrableOn (fun s ↦ TauCeti.W1p.gradient v s) (Ioo a b) volume :=
          ((Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
            (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
        have hIoc_bound : ∀ {p q : ℝ}, p ≤ q → p ∈ Ioo a b → q ∈ Ioo a b →
            (∫ s in Ioc p q, TauCeti.W1p.gradient v s) ^ 2 ≤
              (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 := by
          intro p q hpq hp hq
          have hsub_Ioc : Ioc p q ⊆ Ioo a b := fun s hs ↦
            ⟨lt_trans hp.1 hs.1, lt_of_le_of_lt hs.2 hq.2⟩
          have hlen_le : q - p ≤ b - a := by linarith [hp.1, hq.2]
          set J := ∫ s in Ioc p q, TauCeti.W1p.gradient v s
          set t : ℝ := J / (b - a)
          have hamgm_int : ∫ s in Ioc p q, 2 * t * TauCeti.W1p.gradient v s ≤
              ∫ s in Ioc p q, (t ^ 2 + (TauCeti.W1p.gradient v s) ^ 2) := by
            refine setIntegral_mono_on ((hint_g.mono_set hsub_Ioc).const_mul (2 * t))
              ((integrableOn_const (by simp)).add (hgrad_sq_int.mono_set hsub_Ioc))
              measurableSet_Ioc fun s _ ↦ ?_
            nlinarith [sq_nonneg (t - TauCeti.W1p.gradient v s)]
          have hlhs : ∫ s in Ioc p q, 2 * t * TauCeti.W1p.gradient v s =
              2 * (J ^ 2 / (b - a)) := by
            rw [MeasureTheory.integral_const_mul]
            simp only [t, J]
            ring
          have hrhs : ∫ s in Ioc p q, (t ^ 2 + (TauCeti.W1p.gradient v s) ^ 2) ≤
              J ^ 2 / (b - a) + ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 := by
            rw [integral_add (integrableOn_const (by simp)) (hgrad_sq_int.mono_set hsub_Ioc)]
            have h1 : ∫ _ in Ioc p q, t ^ 2 ≤ J ^ 2 / (b - a) := by
              rw [MeasureTheory.integral_const, smul_eq_mul]
              have hvol_ioc : (volume.restrict (Ioc p q)).real univ = q - p := by
                simp [Measure.real, Real.volume_Ioc, hpq]
              rw [hvol_ioc]
              have hmul : (q - p) * t ^ 2 ≤ (b - a) * t ^ 2 :=
                mul_le_mul_of_nonneg_right hlen_le (sq_nonneg t)
              have heq_t : (b - a) * t ^ 2 = J ^ 2 / (b - a) := by
                simp only [t]; field_simp [hba_pos.ne']
              linarith
            have h2 : ∫ s in Ioc p q, (TauCeti.W1p.gradient v s) ^ 2 ≤
                ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 :=
              setIntegral_mono_set hgrad_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
                (Eventually.of_forall hsub_Ioc)
            linarith
          have hdiv_le : J ^ 2 / (b - a) ≤ ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2 := by
            linarith
          have hmul_ba := (div_le_iff₀ hba_pos).1 hdiv_le
          linarith
        rcases le_total y x with hyx | hxy
        · rw [hrep_diff, intervalIntegral.integral_of_le hyx]
          exact hIoc_bound hyx hy hx
        · rw [hrep_diff, intervalIntegral.integral_symm, neg_sq,
            intervalIntegral.integral_of_le hxy]
          exact hIoc_bound hxy hx hy
      exact hrep_diff_sq
    have hmean_eq : rep x - m = (b - a)⁻¹ * ∫ y in Ioo a b, (rep x - rep y) := by
      have hint_c : ∫ _ in Ioo a b, rep x = (b - a) * rep x := by
        simp [Measure.real, Real.volume_Ioo, hab.le]
      have hint_v : ∫ y in Ioo a b, rep y = ∫ y in Ioo a b, TauCeti.W1p.value v y :=
        (integral_congr_ae hval_rep).symm
      have hint_sub : ∫ y in Ioo a b, (rep x - rep y) =
          (∫ _ in Ioo a b, rep x) - (∫ y in Ioo a b, rep y) :=
        integral_sub (integrableOn_const (by simp)) (hval_int.congr_fun_ae hval_rep)
      rw [hint_sub, hint_c, hint_v]
      simp only [m]
      field_simp [hba_pos.ne']
    set d : ℝ := rep x - m
    have hint_diff : ∫ y in Ioo a b, (rep x - rep y) = (b - a) * d := by
      rw [hmean_eq]
      field_simp [hba_pos.ne']
    have hint_jensen : ∫ y in Ioo a b, 2 * d * (rep x - rep y) ≤
        ∫ y in Ioo a b, (d ^ 2 + (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) := by
      refine setIntegral_mono_on
        (((integrableOn_const (C := rep x) (by simp)).sub
          (hval_int.congr_fun_ae hval_rep)).const_mul (2 * d))
        (integrableOn_const (by simp)) measurableSet_Ioo fun y hy ↦ ?_
      nlinarith [sq_nonneg (d - (rep x - rep y)), hdiff_y y hy]
    have hlhs_j : ∫ y in Ioo a b, 2 * d * (rep x - rep y) = 2 * (b - a) * d ^ 2 := by
      rw [MeasureTheory.integral_const_mul, hint_diff]
      ring
    have hrhs_j : ∫ _ in Ioo a b,
        (d ^ 2 + (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) =
        (b - a) * (d ^ 2 + (b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) := by
      simp [Measure.real, Real.volume_Ioo, hab.le]
    have hmul_j : (b - a) * d ^ 2 ≤
        (b - a) * ((b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul_j hba_pos
  have hsq_bound : ∀ x : ℝ, (rep x) ^ 2 ≤ 2 * (rep x - m) ^ 2 + 2 * m ^ 2 := fun x ↦ by
    nlinarith [sq_nonneg (rep x - 2 * m)]
  have hint_step : ∫ x in Ioo a b, (TauCeti.W1p.value v x) ^ 2 ≤
      ∫ _ in Ioo a b,
        (2 * ((b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) + 2 * m ^ 2) := by
    have h1 : ∫ x in Ioo a b, (TauCeti.W1p.value v x) ^ 2 = ∫ x in Ioo a b, (rep x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hval_rep] with x hx
      rw [hx]
    rw [h1]
    refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
    · refine hval_sq_int.congr_fun_ae ?_
      filter_upwards [hval_rep] with x hx
      rw [hx]
    · exact (hsq_bound x).trans (by linarith [hpt x hx])
  have hconst_eval : ∫ _ in Ioo a b,
      (2 * ((b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) + 2 * m ^ 2) =
      2 * (b - a) ^ 2 * (∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) +
      2 * (b - a)⁻¹ * (∫ y in Ioo a b, TauCeti.W1p.value v y) ^ 2 := by
    rw [MeasureTheory.integral_const, smul_eq_mul]
    have hvol : (volume.restrict (Ioo a b)).real univ = b - a := by
      simp [Measure.real, Real.volume_Ioo, hab.le]
    have hm_sq : (b - a) * (2 * m ^ 2) =
        2 * (b - a)⁻¹ * (∫ y in Ioo a b, TauCeti.W1p.value v y) ^ 2 := by
      simp only [m]
      field_simp [hba_pos.ne']
    rw [hvol]
    linarith [show (b - a) * (2 * ((b - a) * ∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) +
        2 * m ^ 2) =
        2 * (b - a) ^ 2 * (∫ s in Ioo a b, (TauCeti.W1p.gradient v s) ^ 2) +
        (b - a) * (2 * m ^ 2) by ring]
  exact hint_step.trans_eq hconst_eval

private lemma hSpace_inner_eq_integral {L : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (omegaInterval L))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo (-L) L, f x * g x :=
  inner_hSpace_eq_integral f g

private lemma valueL_vSpace_apply {L : ℝ} (u : VSpace L) :
    (TauCeti.W1p.valueL (mu := volume) (Omega := omegaInterval L) (p := 2) u : HSpace L) =
      TauCeti.W1p.value u :=
  TauCeti.W1p.valueL_apply u

/-- Every norm-bounded sequence in `HSpace L` admits a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace_hSpace {L : ℝ} {f : ℕ → HSpace L}
    (hf : IsBounded (range f)) :
    ∃ (f₀ : HSpace L) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (f (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) f₀)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (HSpace L)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional
      (by norm_num) (by norm_num)
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := HSpace L)
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hf) (fun n ↦ mem_range_self n)

/-- Every sequence bounded in `VSpace L` admits a subsequence converging weakly in `VSpace L`,
strongly in `HSpace L` (via Rellich--Kondrachov), and weakly in gradient in `HSpace L`. -/
theorem exists_subseq_weak_vSpace_and_strong_hSpace {L : ℝ} (hL : 0 < L) {u : ℕ → VSpace L}
    (hu : IsBounded (range u)) :
    ∃ (u₀ : VSpace L) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (VSpace L) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (VSpace L) u₀)) ∧
      Tendsto (fun k ↦ TauCeti.W1p.value (u (φ k))) atTop
        (𝓝 (TauCeti.W1p.value u₀)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient (u (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient u₀))) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VSpace L)) :=
    TauCeti.W1p.surjective_inclusionInDoubleDual (mu := volume) (Omega := omegaInterval L)
      (p := 2) (by norm_num) (by norm_num)
  obtain ⟨u₀, φ, hφ, hu_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (𝕜 := ℝ) (E := VSpace L) (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu)
    (fun n ↦ mem_range_self n)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu
  let M : ℝ := max C 0 + ‖u₀‖
  let v : ℕ → VSpace L := fun k ↦ u (φ k) - u₀
  have hv_grad_bound : ∀ k : ℕ, ‖TauCeti.W1p.gradient (v k)‖ ≤ M := fun k ↦ by
    have h1 : ‖TauCeti.W1p.gradient (v k)‖ ≤ ‖v k‖ := TauCeti.W1p.norm_gradient_le (v k)
    have h2 : ‖v k‖ ≤ ‖u (φ k)‖ + ‖u₀‖ := norm_sub_le _ _
    have h3 : ‖u (φ k)‖ ≤ max C 0 := (hC _ (mem_range_self (φ k))).trans (le_max_left C 0)
    linarith
  have hv_val_weak : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (TauCeti.W1p.value (v k))) atTop
      (𝓝 0) := by
    let Vop : VSpace L →L[ℝ] HSpace L :=
      TauCeti.W1p.valueL (mu := volume) (Omega := omegaInterval L) (p := 2)
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
    have hw := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu_weak (f.comp Vop)
    have hsub : Tendsto (fun k ↦ (f.comp Vop) (u (φ k)) - (f.comp Vop) u₀) atTop
        (𝓝 ((f.comp Vop) u₀ - (f.comp Vop) u₀)) :=
      hw.sub tendsto_const_nhds
    rw [sub_self] at hsub
    have heq : (fun k ↦ f (TauCeti.W1p.value (v k))) =
        fun k ↦ (f.comp Vop) (u (φ k)) - (f.comp Vop) u₀ := by
      funext k
      have hv_eq : (TauCeti.W1p.value (v k) : HSpace L) = Vop (u (φ k)) - Vop u₀ := by
        dsimp only [Vop, v]
        rw [← valueL_vSpace_apply, map_sub]
        rfl
      rw [hv_eq, map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [heq]
    convert hsub using 2
    exact map_zero f
  have hval_strong : Tendsto (fun k ↦ TauCeti.W1p.value (u (φ k))) atTop
      (𝓝 (TauCeti.W1p.value u₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hval_sub : ∀ k : ℕ, ‖TauCeti.W1p.value (u (φ k)) - TauCeti.W1p.value u₀‖ =
        ‖TauCeti.W1p.value (v k)‖ := fun k ↦ by
      simp only [v, ← TauCeti.W1p.valueL_apply, map_sub]
    simp_rw [hval_sub]
    have hsq_zero : Tendsto (fun k ↦ ‖TauCeti.W1p.value (v k)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (sq_nonneg _),
        fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (8 * L ^ 2 * M ^ 2 / (ε / 2))
      have hN_pos : 0 < N := by
        by_contra h0
        push Not at h0
        have hN0 : (N : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h0
        rw [hN0] at hN
        have hnonneg : 0 ≤ 8 * L ^ 2 * M ^ 2 / (ε / 2) := by positivity
        linarith
      have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
      let δ : ℝ := (2 * L) / (N : ℝ)
      have hδ_pos : 0 < δ := div_pos (by linarith) hN_real_pos
      let pt : ℕ → ℝ := fun j ↦ -L + (j : ℝ) * δ
      have hpt_step : ∀ j : ℕ, pt (j + 1) - pt j = δ := fun j ↦ by
        simp only [pt, Nat.cast_add, Nat.cast_one]
        ring
      have hpt_bounds : ∀ j ∈ Finset.range N, -L ≤ pt j ∧ pt (j + 1) ≤ L := by
        intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
        simp only [pt, δ]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
        calc -L + ((j + 1 : ℕ) : ℝ) * (2 * L / (N : ℝ))
            ≤ -L + (N : ℝ) * (2 * L / (N : ℝ)) := by gcongr
          _ = L := by field_simp [hN_real_pos.ne']; ring
      have hsum_eq : ∀ (g : HSpace L),
          ∫ x in Ioo (-L) L, (g x) ^ 2 =
            ∑ j ∈ Finset.range N, ∫ x in Ioo (pt j) (pt (j + 1)), (g x) ^ 2 := by
        intro g
        have hint_g : IntegrableOn (fun x ↦ (g x) ^ 2) (Ioo (-L) L) volume :=
          ((Lp.memLp g).integrable_mul (Lp.memLp g)).congr (ae_of_all _ fun x ↦ by simp [sq])
        have hpart_ae : (Ioo (-L) L : Set ℝ) =ᵐ[volume]
            (⋃ j ∈ Finset.range N, Ioo (pt j) (pt (j + 1))) := by
          have hsub_u : (⋃ j ∈ Finset.range N, Ioo (pt j) (pt (j + 1))) ⊆ Ioo (-L) L := by
            refine iUnion₂_subset fun j hj ↦ Ioo_subset_Ioo ?_ ?_
            · exact (hpt_bounds j hj).1
            · exact (hpt_bounds j hj).2
          have hdiff_sub : Ioo (-L) L \ (⋃ j ∈ Finset.range N, Ioo (pt j) (pt (j + 1))) ⊆
              ((Finset.range (N + 1)).image pt : Set ℝ) := by
            intro x hx
            simp only [Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and] at hx
            rcases hx with ⟨hxI, hx_not⟩
            let j : ℕ := ⌊(x + L) / δ⌋₊
            have hj_lt : j < N := by
              rw [Nat.floor_lt (div_nonneg (by linarith [hxI.1]) hδ_pos.le), div_lt_iff₀ hδ_pos]
              have hNδ : (N : ℝ) * δ = 2 * L := by
                simp only [δ]; field_simp [hN_real_pos.ne']
              linarith [hxI.2]
            have hlo : pt j ≤ x := by
              have hfl : (j : ℝ) ≤ (x + L) / δ :=
                Nat.floor_le (div_nonneg (by linarith [hxI.1]) hδ_pos.le)
              have hmul : (j : ℝ) * δ ≤ x + L := (le_div_iff₀ hδ_pos).1 hfl
              simp only [pt]; linarith
            have hhi : x ≤ pt (j + 1) := by
              have hfl : (x + L) / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
              have hmul : x + L < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).1 hfl
              simp only [pt, Nat.cast_add, Nat.cast_one]; linarith
            have heq_end : x = pt j ∨ x = pt (j + 1) := by
              by_contra hne
              push Not at hne
              exact hx_not j (Finset.mem_range.2 hj_lt)
                ⟨lt_of_le_of_ne hlo (Ne.symm hne.1), lt_of_le_of_ne hhi hne.2⟩
            simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
            rcases heq_end with hxj | hxj1
            · exact ⟨j, Nat.lt_succ_of_lt hj_lt, hxj.symm⟩
            · exact ⟨j + 1, Nat.succ_lt_succ hj_lt, hxj1.symm⟩
          refine ae_eq_set.2 ⟨measure_mono_null hdiff_sub ((Finset.finite_toSet _).measure_zero _),
            ?_⟩
          rw [Set.sdiff_eq_empty.2 hsub_u, measure_empty]
        rw [setIntegral_congr_set hpart_ae,
          MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioo)]
        · intro i _ j _ hij
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · refine disjoint_left.2 fun x hxi hxj ↦ ?_
            have hle : pt (i + 1) ≤ pt j := by
              simp only [pt]
              have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
              nlinarith
            linarith [hxi.2, hxj.1]
          · exact absurd rfl hij
          · refine disjoint_left.2 fun x hxi hxj ↦ ?_
            have hle : pt (j + 1) ≤ pt i := by
              simp only [pt]
              have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
              nlinarith
            linarith [hxj.2, hxi.1]
        · intro j hj
          exact hint_g.mono_set (Ioo_subset_Ioo (hpt_bounds j hj).1 (hpt_bounds j hj).2)
      have hterm_lim : ∀ j ∈ Finset.range N,
          Tendsto (fun k ↦ (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2)
            atTop (𝓝 0) := by
        intro j hj
        have hmem_ind : MemLp ((Ioo (pt j) (pt (j + 1))).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
            (volume.restrict (Ioo (-L) L)) :=
          (memLp_const (1 : ℝ)).indicator measurableSet_Ioo.nullMeasurableSet
        let indJ : HSpace L := toHSpace hmem_ind
        have hlim_int : Tendsto
            (fun k ↦ ∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) atTop (𝓝 0) := by
          have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hv_val_weak
            (InnerProductSpace.toDual ℝ (HSpace L) indJ)
          have heq_k : ∀ k : ℕ,
              (InnerProductSpace.toDual ℝ (HSpace L) indJ) (TauCeti.W1p.value (v k)) =
              ∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y := by
            intro k
            let vk_val : HSpace L := TauCeti.W1p.value (v k)
            change ⟪indJ, vk_val⟫_ℝ = ∫ y in Ioo (pt j) (pt (j + 1)), vk_val y
            rw [inner_hSpace_eq_integral, ← integral_indicator measurableSet_Ioo,
              ← integral_indicator measurableSet_Ioo]
            have hsub_j : Ioo (pt j) (pt (j + 1)) ⊆ Ioo (-L) L :=
              Ioo_subset_Ioo (hpt_bounds j hj).1 (hpt_bounds j hj).2
            refine integral_congr_ae ?_
            have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (toHSpace_ae_eq hmem_ind)
            filter_upwards [h1] with x hx
            by_cases hxL : x ∈ Ioo (-L) L
            · have hx' : indJ x =
                  (Ioo (pt j) (pt (j + 1))).indicator (fun _ : ℝ ↦ (1 : ℝ)) x := hx hxL
              simp only [indicator_of_mem hxL, hx']
              by_cases hxj : x ∈ Ioo (pt j) (pt (j + 1))
              · simp [hxj]
              · simp [hxj]
            · have hnot : x ∉ Ioo (pt j) (pt (j + 1)) := fun h ↦ hxL (hsub_j h)
              simp [hxL, hnot]
          have heq_0 : (InnerProductSpace.toDual ℝ (HSpace L) indJ) (0 : HSpace L) = 0 := map_zero _
          have h1' : Tendsto
              (fun k ↦ (InnerProductSpace.toDual ℝ (HSpace L) indJ) (TauCeti.W1p.value (v k)))
              atTop (𝓝 ((InnerProductSpace.toDual ℝ (HSpace L) indJ) (0 : HSpace L))) := h1
          simp_rw [heq_k, heq_0] at h1'
          exact h1'
        have hpow := (continuous_pow 2).continuousAt.tendsto.comp hlim_int
        simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using hpow
      have hsum_zero : Tendsto
          (fun k ↦ ∑ j ∈ Finset.range N,
            (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2)
          atTop (𝓝 0) := by
        have hrec : ∀ m : ℕ, m ≤ N → Tendsto
            (fun k ↦ ∑ j ∈ Finset.range m,
              (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2)
            atTop (𝓝 0) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            simp_rw [Finset.sum_range_succ]
            simpa only [add_zero] using (ih (Nat.le_of_succ_le hm)).add
              (hterm_lim m (Finset.mem_range.2 hm))
        exact hrec N le_rfl
      have hsum_lim : Tendsto
          (fun k ↦ 2 * δ⁻¹ * ∑ j ∈ Finset.range N,
            (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hsum_zero.const_mul (2 * δ⁻¹)
      have hfirst_lt : 2 * δ ^ 2 * M ^ 2 < ε / 2 := by
        have h1 : 2 * δ ^ 2 * M ^ 2 = (8 * L ^ 2 * M ^ 2 / (N : ℝ)) / (N : ℝ) := by
          simp only [δ]
          field_simp [hN_real_pos.ne']
          ring
        have hdiv1 : 8 * L ^ 2 * M ^ 2 / (N : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hN_real_pos]
          have h2 := (div_lt_iff₀ (half_pos hε)).1 hN
          linarith
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        have h2 : (8 * L ^ 2 * M ^ 2 / (N : ℝ)) / (N : ℝ) ≤ 8 * L ^ 2 * M ^ 2 / (N : ℝ) :=
          div_le_self (by positivity) hN_ge1
        linarith
      filter_upwards [(tendsto_order.1 hsum_lim).2 (ε / 2) (half_pos hε)] with k hk
      let vk_val : HSpace L := TauCeti.W1p.value (v k)
      have hnorm_eq : ‖vk_val‖ ^ 2 = ∫ x in Ioo (-L) L, (vk_val x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards with x
        ring
      change ‖vk_val‖ ^ 2 < ε
      rw [hnorm_eq, hsum_eq vk_val]
      have hsum_le : ∑ j ∈ Finset.range N,
          ∫ x in Ioo (pt j) (pt (j + 1)), (vk_val x) ^ 2 ≤
          2 * δ ^ 2 * ‖TauCeti.W1p.gradient (v k)‖ ^ 2 +
          2 * δ⁻¹ * ∑ j ∈ Finset.range N,
            (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2 := by
        have hterm_le : ∀ j ∈ Finset.range N,
            ∫ x in Ioo (pt j) (pt (j + 1)), (vk_val x) ^ 2 ≤
              2 * δ ^ 2 * (∫ s in Ioo (pt j) (pt (j + 1)), (TauCeti.W1p.gradient (v k) s) ^ 2) +
              2 * δ⁻¹ * (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2 := by
          intro j hj
          have h1 := subinterval_sq_integral_le hL (by linarith [hpt_step j])
            (hpt_bounds j hj).1 (hpt_bounds j hj).2 (v k)
          rwa [hpt_step j] at h1
        have hgrad_norm_eq : ‖TauCeti.W1p.gradient (v k)‖ ^ 2 =
            ∑ j ∈ Finset.range N,
              ∫ s in Ioo (pt j) (pt (j + 1)), (TauCeti.W1p.gradient (v k) s) ^ 2 := by
          have h1 : ‖TauCeti.W1p.gradient (v k)‖ ^ 2 =
              ∫ x in Ioo (-L) L, (TauCeti.W1p.gradient (v k) x) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, hSpace_inner_eq_integral]
            refine integral_congr_ae ?_
            filter_upwards with x
            ring
          rw [h1]
          exact hsum_eq (TauCeti.W1p.gradient (v k))
        calc ∑ j ∈ Finset.range N, ∫ x in Ioo (pt j) (pt (j + 1)), (vk_val x) ^ 2
            ≤ ∑ j ∈ Finset.range N,
                (2 * δ ^ 2 * (∫ s in Ioo (pt j) (pt (j + 1)), (TauCeti.W1p.gradient (v k) s) ^ 2) +
                2 * δ⁻¹ * (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2) :=
              Finset.sum_le_sum hterm_le
          _ = 2 * δ ^ 2 * (∑ j ∈ Finset.range N,
                ∫ s in Ioo (pt j) (pt (j + 1)), (TauCeti.W1p.gradient (v k) s) ^ 2) +
              2 * δ⁻¹ * (∑ j ∈ Finset.range N,
                (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 2 * δ ^ 2 * ‖TauCeti.W1p.gradient (v k)‖ ^ 2 +
              2 * δ⁻¹ * ∑ j ∈ Finset.range N,
                (∫ y in Ioo (pt j) (pt (j + 1)), TauCeti.W1p.value (v k) y) ^ 2 := by
              rw [hgrad_norm_eq]
      have hgrad_sq_le : ‖TauCeti.W1p.gradient (v k)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv_grad_bound k) 2
      have hcoeff_nonneg : 0 ≤ 2 * δ ^ 2 := by positivity
      nlinarith
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hgrad_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient (u (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ (HSpace L) (TauCeti.W1p.gradient u₀))) := by
    let G : VSpace L →L[ℝ] HSpace L :=
      TauCeti.W1p.gradientL (mu := volume) (Omega := omegaInterval L) (p := 2)
    have hG_apply : ∀ w : VSpace L, G w = TauCeti.W1p.gradient w := fun w ↦ by
      dsimp only [G]
      exact TauCeti.W1p.gradientL_apply (w : TauCeti.W1p volume (omegaInterval L) 2)
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
    have hw := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu_weak (f.comp G)
    have heq : (fun k ↦ f (TauCeti.W1p.gradient (u (φ k)))) =
        fun k ↦ (f.comp G) (u (φ k)) := by
      funext k
      rw [ContinuousLinearMap.comp_apply, hG_apply]
    have heq0 : f (TauCeti.W1p.gradient u₀) = (f.comp G) u₀ := by
      rw [ContinuousLinearMap.comp_apply, hG_apply]
    rw [heq, heq0]
    exact hw
  exact ⟨u₀, φ, hφ, hu_weak, hval_strong, hgrad_weak⟩

/-- Strong convergence `g_k → g` in `HSpace L` from weak convergence `g_k ⇀ g` and convergence of
the `β`-weighted `L²` energy `∫ β g_k² → ∫ β g²` (`\eqref{claim4-08}`). -/
theorem tendsto_gradient_of_weighted_norm_sq_tendsto {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {g : ℕ → HSpace L} {g₀ : HSpace L}
    (hg_weak : Tendsto (fun k ↦ toWeakSpace ℝ (HSpace L) (g k)) atTop
      (𝓝 (toWeakSpace ℝ (HSpace L) g₀)))
    (henergy : Tendsto
      (fun k ↦ ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g k x) ^ 2) atTop
      (𝓝 (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2))) :
    Tendsto g atTop (𝓝 g₀) := by
  obtain ⟨βmin, βmax, hβmin_pos, _, hβ_ae⟩ := hcoeff.exists_ae_beta_bounds
  have hβ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value β x| ≤ βmax := by
    filter_upwards [hβ_ae] with x hx
    rw [abs_of_pos (lt_of_lt_of_le hβmin_pos hx.1)]
    exact hx.2
  have hβg₀_mem : MemLp (fun x ↦ TauCeti.W1p.value β x * g₀ x) 2
      (volume.restrict (Ioo (-L) L)) :=
    memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs (Lp.memLp g₀)
  let βg₀ : HSpace L := toHSpace hβg₀_mem
  have hinner_lim : Tendsto
      (fun k ↦ ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x * g k x) atTop
      (𝓝 (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2)) := by
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hg_weak
      (InnerProductSpace.toDual ℝ (HSpace L) βg₀)
    have heq_k : ∀ k : ℕ,
        (InnerProductSpace.toDual ℝ (HSpace L) βg₀) (g k) =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x * g k x := by
      intro k
      rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [toHSpace_ae_eq hβg₀_mem] with x hx
      rw [hx]
    have heq_0 : (InnerProductSpace.toDual ℝ (HSpace L) βg₀) g₀ =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2 := by
      rw [InnerProductSpace.toDual_apply_apply, inner_hSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [toHSpace_ae_eq hβg₀_mem] with x hx
      rw [hx]
      ring
    simp_rw [heq_k, heq_0] at h1
    exact h1
  have hdiff_int : Tendsto
      (fun k ↦ ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g k x - g₀ x) ^ 2) atTop
      (𝓝 0) := by
    have hcomb := (henergy.sub (hinner_lim.const_mul 2)).add
      (tendsto_const_nhds (x := ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2))
    have hzero : (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) -
        2 * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) +
        (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) = 0 := by ring
    rw [hzero] at hcomb
    have heq : ∀ k : ℕ,
        (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g k x) ^ 2) -
          2 * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x * g k x) +
          (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g₀ x) ^ 2) =
        ∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g k x - g₀ x) ^ 2 := by
      intro k
      have hint1 : Integrable (fun x ↦ TauCeti.W1p.value β x * (g k x) ^ 2)
          (volume.restrict (Ioo (-L) L)) :=
        ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
          (Lp.memLp (g k))).integrable_mul (Lp.memLp (g k))).congr
          (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
      have hint2 : Integrable (fun x ↦ TauCeti.W1p.value β x * g₀ x * g k x)
          (volume.restrict (Ioo (-L) L)) :=
        hβg₀_mem.integrable_mul (Lp.memLp (g k))
      have hint3 : Integrable (fun x ↦ TauCeti.W1p.value β x * (g₀ x) ^ 2)
          (volume.restrict (Ioo (-L) L)) :=
        ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
          (Lp.memLp g₀)).integrable_mul (Lp.memLp g₀)).congr
          (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
      have hint12 : Integrable (fun x ↦ TauCeti.W1p.value β x * (g k x) ^ 2 -
          2 * (TauCeti.W1p.value β x * g₀ x * g k x)) (volume.restrict (Ioo (-L) L)) :=
        hint1.sub (hint2.const_mul 2)
      have h12 : (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * (g k x) ^ 2) -
          2 * (∫ x in Ioo (-L) L, TauCeti.W1p.value β x * g₀ x * g k x) =
          ∫ x in Ioo (-L) L, (TauCeti.W1p.value β x * (g k x) ^ 2 -
            2 * (TauCeti.W1p.value β x * g₀ x * g k x)) := by
        rw [← MeasureTheory.integral_const_mul, ← integral_sub hint1 (hint2.const_mul 2)]
      rw [h12, ← integral_add hint12 hint3]
      refine integral_congr_ae ?_
      filter_upwards with x
      ring
    simp_rw [heq] at hcomb
    exact hcomb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun k ↦ ‖g k - g₀‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff_int.const_mul βmin⁻¹)
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    have hnorm_sq : ‖g k - g₀‖ ^ 2 = ∫ x in Ioo (-L) L, (g k x - g₀ x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g k) g₀] with x hx
      rw [hx, Pi.sub_apply, sq]
    rw [hnorm_sq, ← MeasureTheory.integral_const_mul]
    have hdiff_mem : MemLp (fun x ↦ g k x - g₀ x) 2 (volume.restrict (Ioo (-L) L)) :=
      (Lp.memLp (g k)).sub (Lp.memLp g₀)
    have hint_lhs : Integrable (fun x ↦ (g k x - g₀ x) ^ 2) (volume.restrict (Ioo (-L) L)) :=
      (hdiff_mem.integrable_mul hdiff_mem).congr (ae_of_all _ fun x ↦ by simp [sq])
    have hint_rhs : Integrable (fun x ↦ βmin⁻¹ * (TauCeti.W1p.value β x * (g k x - g₀ x) ^ 2))
        (volume.restrict (Ioo (-L) L)) := by
      have h1 : Integrable (fun x ↦ TauCeti.W1p.value β x * (g k x - g₀ x) ^ 2)
          (volume.restrict (Ioo (-L) L)) :=
        ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) βmax hβ_abs
          hdiff_mem).integrable_mul hdiff_mem).congr
          (ae_of_all _ fun x ↦ by simp [sq, mul_assoc])
      exact h1.const_mul βmin⁻¹
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hβ_ae] with x hx
    rw [← mul_assoc]
    have h1 : 1 ≤ βmin⁻¹ * TauCeti.W1p.value β x :=
      (one_le_inv_mul₀ hβmin_pos).2 hx.1
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end Compactness

end Papers.arxiv_2104_10417

end
