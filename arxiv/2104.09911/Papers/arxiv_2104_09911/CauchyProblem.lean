/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.CauchySemigroup
public import Papers.arxiv_2104_09911.LinearCriterion
public import Papers.arxiv_2104_09911.SemilinearMap

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

/-!
# Cauchy Problem Well-Posedness, Erratum #2 (`λ = 0`), and Symmetric Invariance

Formalization of Subsection 3.1.1 (Theorem `\ref{well3}` and Proposition `\ref{coro1}`),
Erratum #2 (non-density at `λ = 0` and Kirchhoff subspace well-posedness), and
permutation-symmetric subspace invariance from Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Nonlinearity regularity**: `contDiff_perturbedSineGordonNonlinearity` and
   `contDiff_sineGordonNonlinearity` (`ContDiff ℝ 2` on `H¹(Y) × L²(Y)`).
2. **Erratum #2 (`λ = 0`)**: `not_dense_hamiltonianGenerator_domain_zero`,
   `not_exists_semigroup_hamiltonianGenerator_zero`,
   `not_exists_linearizedSineGordonSemigroup_zero`, and
   `sineGordon_zero_subspace_wellPosed_and_contDiff`.
3. **Well-posedness (`\ref{well3}`) and linearized semigroup (`\ref{coro1}`)**:
   `sineGordon_wellPosed_and_contDiff`, `perturbedSineGordon_wellPosed_and_contDiff`,
   `exists_linearizedSineGordonSemigroup`, `sineGordon_local_wellPosed`,
   `proposition_coro1_linearized_global_wellPosed`, and `wellPosedness_nonempty_witness`.
4. **Symmetric invariance**: `invariant_symmetricEnergySubspace_linearizedSemigroup` and
   `invariant_symmetricEnergySubspace_freeSemigroup`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti.Semigroups
open scoped ContDiff ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (W1p Wkp)
open TauCeti.W1p (abs_halfLineEval_le_norm halfLineEval halfLineOpens value_ae_eq_halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2Val)

/-! ### 1. `C²` Regularity of the Sine-Gordon Nonlinearities -/

private lemma ae_hl_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (halfLineOpens : Set ℝ), P x) ↔
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by rw [TauCeti.W1p.coe_halfLineOpens]

private lemma linearPMap_congr_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E →ₗ.[ℝ] E} (h : P = Q) {z : E} (hz₁ : z ∈ P.domain) (hz₂ : z ∈ Q.domain) :
    P ⟨z, hz₁⟩ = Q ⟨z, hz₂⟩ := by subst h; rfl

private lemma sum_c_halfLineEval_H2 (c : Fin 3 → ℝ) (u : TricrystalH2) :
    ∑ j : Fin 3, c j * halfLineEval ((tricrystalH2ToH1CLM u) j) 0 =
      ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [tricrystalH2ToH1CLM_apply, TauCeti.Wkp.halfLineH2Val_def]

private lemma hl_l2_inner_eq (f g : HalfLineL2) :
    ⟪f, g⟫_ℝ = ∫ x in Ioi (0 : ℝ), (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  exact congrArg (fun S : Set ℝ ↦ ∫ x in S, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x)
    TauCeti.W1p.coe_halfLineOpens

private lemma norm_lp_le_mul_norm_h1 (g : HalfLineL2) (u : HalfLineH1) {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ᵐ x ∂volume.restrict (Ioi 0), |(g : ℝ → ℝ) x| ≤ C * |halfLineEval u x|) :
    ‖g‖ ≤ C * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  have hgn : ‖g‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ((g : ℝ → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hl_l2_inner_eq]; simp only [← sq]
  have hun : ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 2 = ‖W1p.value u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hl_l2_inner_eq]; simp only [← sq]
    exact integral_congr_ae <| by filter_upwards [value_ae_eq_halfLineEval u] with x hx; rw [hx]
  have hu_le : ‖W1p.value u‖ ≤ ‖u‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith [sq_nonneg ‖W1p.gradient u‖]
  have hm_g : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
    rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp g
  have hm_u : MemLp (W1p.value u : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
    rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp _
  have hm_ue := hm_u.ae_eq (value_ae_eq_halfLineEval u)
  have hle := integral_mono_ae ((memLp_two_iff_integrable_sq hm_g.aestronglyMeasurable).mp hm_g)
    (((memLp_two_iff_integrable_sq hm_ue.aestronglyMeasurable).mp hm_ue).const_mul (C ^ 2)) <| by
      filter_upwards [hpt] with x hx
      rw [← sq_abs ((g : ℝ → ℝ) x), ← sq_abs (halfLineEval u x), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [← hgn, integral_const_mul, hun, ← mul_pow] at hle
  exact hle.trans (pow_le_pow_left₀ (mul_nonneg hC (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hu_le hC) 2)

private lemma norm_sin_sub_le' (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := Real.sin)
    (fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt)
    (fun x _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    convex_univ (mem_univ b) (mem_univ a)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h

private lemma norm_cos_sub_le' (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := Real.cos)
    (fun x _ ↦ (Real.hasDerivAt_cos x).differentiableAt)
    (fun x _ ↦ by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
    convex_univ (mem_univ b) (mem_univ a)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h

private lemma abs_sub_zero_le_sq_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, |f' t| ≤ |t|) (h : ℝ) : |f h| ≤ h ^ 2 := by
  have hm := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le (C := |h|) (f := f)
    (fun t _ ↦ (hd t).differentiableAt) (fun t ht ↦ by
      rw [Real.norm_eq_abs, (hd t).deriv]; refine (hb t).trans ?_
      rcases le_total 0 h with hh | hh
      · rw [uIcc_of_le hh] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg hh]; exact ht.2
      · rw [uIcc_of_ge hh] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hh]; linarith [ht.1])
    left_mem_uIcc right_mem_uIcc
  rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at hm

private lemma sin_taylor_sq_le (a h : ℝ) :
    |Real.sin (a + h) - Real.sin a - Real.cos a * h| ≤ h ^ 2 := by
  refine abs_sub_zero_le_sq_of_deriv (f := fun t ↦ Real.sin (a + t) - Real.sin a - Real.cos a * t)
    (f' := fun t ↦ Real.cos (a + t) - Real.cos a) (by simp) (fun t ↦ ?_) (fun t ↦ ?_) h
  · convert (((hasDerivAt_id' t).const_add a).sin.sub_const _).sub
      ((hasDerivAt_id' t).const_mul (Real.cos a)) using 1; ring
  · simpa [add_sub_cancel_left] using norm_cos_sub_le' (a + t) a

private lemma cos_taylor_sq_le (a h : ℝ) :
    |Real.cos (a + h) - Real.cos a + Real.sin a * h| ≤ h ^ 2 := by
  refine abs_sub_zero_le_sq_of_deriv (f := fun t ↦ Real.cos (a + t) - Real.cos a + Real.sin a * t)
    (f' := fun t ↦ -Real.sin (a + t) + Real.sin a) (by simp) (fun t ↦ ?_) (fun t ↦ ?_) h
  · convert (((hasDerivAt_id' t).const_add a).cos.sub_const _).add
      ((hasDerivAt_id' t).const_mul (Real.sin a)) using 1; ring
  · rw [show -Real.sin (a + t) + Real.sin a = Real.sin a - Real.sin (a + t) by ring]
    exact (norm_sin_sub_le' a (a + t)).trans_eq (by
      rw [show a - (a + t) = -t by ring, abs_neg])

private lemma aesm_halfLineEval (u : HalfLineH1) :
    AEStronglyMeasurable (halfLineEval u) (volume.restrict (Ioi 0)) :=
  ((W1p.continuousOn_halfLineEval u).mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi

private lemma memLp_sin_sub_sin_halfLine' (φ : ℝ → ℝ)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) (p : HalfLineH1) :
    MemLp (fun x ↦ Real.sin (φ x) - Real.sin (halfLineEval p x + φ x)) 2
      (volume.restrict (halfLineOpens : Set ℝ)) := by
  refine (Lp.memLp (W1p.value p)).mono ((Real.continuous_sin.comp_aestronglyMeasurable hφ).sub
    (Real.continuous_sin.comp_aestronglyMeasurable ((aesm_halfLineEval p).add hφ))) ?_
  filter_upwards [value_ae_eq_halfLineEval p] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hx]
  exact (norm_sin_sub_le' _ _).trans_eq
    (by rw [show φ x - (halfLineEval p x + φ x) = -halfLineEval p x by ring, abs_neg])

private lemma memLp_bdd_mul_halfLineEval (w : ℝ → ℝ)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0))) {C : ℝ} (hC : 0 ≤ C)
    (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ C) (k : HalfLineH1) :
    MemLp (fun x ↦ w x * halfLineEval k x) 2 (volume.restrict (halfLineOpens : Set ℝ)) := by
  have hk := (Lp.memLp (W1p.value k)).ae_eq (ae_hl_iff.mpr (value_ae_eq_halfLineEval k))
  refine (hk.const_mul C).mono (hwm.mul (aesm_halfLineEval k)) ?_
  filter_upwards [ae_hl_iff.mp hwb] with x hwx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right hwx (abs_nonneg _)

private def bddMulHalfLineCLM (w : ℝ → ℝ)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0))) {C : ℝ} (hC : 0 ≤ C)
    (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ C) : HalfLineH1 →L[ℝ] HalfLineL2 :=
  LinearMap.mkContinuous
    { toFun := fun k ↦ (memLp_bdd_mul_halfLineEval w hwm hC hwb k).toLp
        (fun x ↦ w x * halfLineEval k x)
      map_add' := fun k₁ k₂ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb (k₁ + k₂)),
          MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb k₁),
          MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb k₂),
          Lp.coeFn_add ((memLp_bdd_mul_halfLineEval w hwm hC hwb k₁).toLp _)
            ((memLp_bdd_mul_halfLineEval w hwm hC hwb k₂).toLp _)] with x h12 h1 h2 ha
        rw [h12, ha, Pi.add_apply, h1, h2, W1p.halfLineEval_add, mul_add]
      map_smul' := fun r k ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb (r • k)),
          MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb k),
          Lp.coeFn_smul r ((memLp_bdd_mul_halfLineEval w hwm hC hwb k).toLp _)] with x hr hk hs
        rw [hr, RingHom.id_apply, hs, Pi.smul_apply, smul_eq_mul, hk, W1p.halfLineEval_smul]; ring }
    C fun k ↦ norm_lp_le_mul_norm_h1 _ k hC <| by
      filter_upwards [ae_hl_iff.mp
        (MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb k)), hwb] with x hx hwx
      change |((memLp_bdd_mul_halfLineEval w hwm hC hwb k).toLp _ : ℝ → ℝ) x| ≤ _
      rw [hx, abs_mul]; exact mul_le_mul_of_nonneg_right hwx (abs_nonneg _)

private lemma bddMulHalfLineCLM_ae (w : ℝ → ℝ)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0))) {C : ℝ} (hC : 0 ≤ C)
    (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ C) (k : HalfLineH1) :
    (bddMulHalfLineCLM w hwm hC hwb k : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ w x * halfLineEval k x := by
  rw [bddMulHalfLineCLM, LinearMap.mkContinuous_apply]
  exact ae_hl_iff.mp (MemLp.coeFn_toLp (memLp_bdd_mul_halfLineEval w hwm hC hwb k))

private lemma contDiff_halfLineSineComp (φ₀ : ℝ → ℝ)
    (hφ₀ : AEStronglyMeasurable φ₀ (volume.restrict (Ioi 0))) :
    ContDiff ℝ 2 (fun u : HalfLineH1 ↦ (memLp_sin_sub_sin_halfLine' φ₀ hφ₀ u).toLp
      (fun x ↦ Real.sin (φ₀ x) - Real.sin (halfLineEval u x + φ₀ x))) := by
  let g : HalfLineH1 → HalfLineL2 := fun u ↦ (memLp_sin_sub_sin_halfLine' φ₀ hφ₀ u).toLp
    (fun x ↦ Real.sin (φ₀ x) - Real.sin (halfLineEval u x + φ₀ x))
  let dg : HalfLineH1 → HalfLineH1 →L[ℝ] HalfLineL2 := fun u ↦
    bddMulHalfLineCLM (fun x ↦ -Real.cos (halfLineEval u x + φ₀ x))
      ((Real.continuous_cos.comp_aestronglyMeasurable ((aesm_halfLineEval u).add hφ₀)).neg)
      zero_le_one (Eventually.of_forall fun x ↦ by rw [abs_neg]; exact Real.abs_cos_le_one _)
  let hsin_bd : ∀ u h : HalfLineH1, ∀ᵐ x ∂volume.restrict (Ioi 0),
      |Real.sin (halfLineEval u x + φ₀ x) * halfLineEval h x| ≤ ‖h‖ := fun u h ↦
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (abs_halfLineEval_le_norm h (mem_Ioi.mp hx).le)
        (abs_nonneg _) zero_le_one).trans (one_mul _).le
  let ddg_pair : HalfLineH1 → HalfLineH1 → HalfLineH1 →L[ℝ] HalfLineL2 := fun u h ↦
    bddMulHalfLineCLM (fun x ↦ Real.sin (halfLineEval u x + φ₀ x) * halfLineEval h x)
      ((Real.continuous_sin.comp_aestronglyMeasurable ((aesm_halfLineEval u).add hφ₀)).mul
        (aesm_halfLineEval h)) (norm_nonneg h) (hsin_bd u h)
  let ddg : HalfLineH1 → HalfLineH1 →L[ℝ] (HalfLineH1 →L[ℝ] HalfLineL2) := fun u ↦
    LinearMap.mkContinuous
      { toFun := ddg_pair u
        map_add' := fun h₁ h₂ ↦ ContinuousLinearMap.ext fun k ↦ Lp.ext <| by
          rw [_root_.add_apply]
          filter_upwards [ae_hl_iff.mpr (bddMulHalfLineCLM_ae _ _ _ _ k),
            ae_hl_iff.mpr (bddMulHalfLineCLM_ae _ _ _ _ k),
            ae_hl_iff.mpr (bddMulHalfLineCLM_ae _ _ _ _ k),
            Lp.coeFn_add (ddg_pair u h₁ k) (ddg_pair u h₂ k)] with x h12 h1 h2 ha
          rw [h12, ha, Pi.add_apply, h1, h2, W1p.halfLineEval_add]; ring
        map_smul' := fun r h ↦ ContinuousLinearMap.ext fun k ↦ Lp.ext <| by
          rw [RingHom.id_apply, _root_.smul_apply]
          filter_upwards [ae_hl_iff.mpr (bddMulHalfLineCLM_ae _ _ _ _ k),
            ae_hl_iff.mpr (bddMulHalfLineCLM_ae _ _ _ _ k),
            Lp.coeFn_smul r (ddg_pair u h k)] with x hr hk hs
          rw [hr, hs, Pi.smul_apply, smul_eq_mul, hk, W1p.halfLineEval_smul]; ring }
      1 fun h ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦
        norm_lp_le_mul_norm_h1 (ddg_pair u h k) k (by positivity) <| by
          filter_upwards [bddMulHalfLineCLM_ae _ _ _ _ k, hsin_bd u h] with x hx hbd
          rw [hx, abs_mul, one_mul]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hddg_cont : Continuous ddg := Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun {v} hv ↦ by
    rw [dist_eq_norm] at hv ⊢
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k ↦
        norm_lp_le_mul_norm_h1 _ k (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_) hv
    rw [_root_.sub_apply, _root_.sub_apply]
    filter_upwards [ae_hl_iff.mp (Lp.coeFn_sub (ddg_pair v h k) (ddg_pair u h k)),
      bddMulHalfLineCLM_ae _ _ _ _ k, bddMulHalfLineCLM_ae _ _ _ _ k,
      ae_restrict_mem measurableSet_Ioi] with x hsub hvx hux hx0
    change |((ddg_pair v h k - ddg_pair u h k : HalfLineL2) : ℝ → ℝ) x| ≤ _
    rw [hsub, Pi.sub_apply, hvx, hux, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
    have hs := norm_sin_sub_le' (halfLineEval v x + φ₀ x) (halfLineEval u x + φ₀ x)
    rw [add_sub_add_right_eq_sub, ← W1p.halfLineEval_sub] at hs
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (hs.trans (abs_halfLineEval_le_norm (v - u) (mem_Ioi.mp hx0).le))
      (abs_halfLineEval_le_norm h (mem_Ioi.mp hx0).le) (abs_nonneg _) (norm_nonneg _))
      (abs_nonneg _)⟩
  have hdg_deriv : ∀ u : HalfLineH1, HasFDerivAt dg (ddg u) u := fun u ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨c, hc, fun {h} hh ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hc.le (norm_nonneg h)) fun k ↦ norm_lp_le_mul_norm_h1 _ k
        (mul_nonneg hc.le (norm_nonneg h)) ?_⟩
    rw [dist_zero_right] at hh; rw [_root_.sub_apply, _root_.sub_apply]
    filter_upwards [ae_hl_iff.mp (Lp.coeFn_sub (dg (u + h) k - dg u k) (ddg_pair u h k)),
      ae_hl_iff.mp (Lp.coeFn_sub (dg (u + h) k) (dg u k)),
      bddMulHalfLineCLM_ae _ _ _ _ k, bddMulHalfLineCLM_ae _ _ _ _ k,
      bddMulHalfLineCLM_ae _ _ _ _ k, ae_restrict_mem measurableSet_Ioi]
      with x hs1 hs2 huh hu hdd hx0
    change |((dg (u + h) k - dg u k - ddg_pair u h k : HalfLineL2) : ℝ → ℝ) x| ≤ _
    have hdiff : ((dg (u + h) k - dg u k - ddg_pair u h k : HalfLineL2) : ℝ → ℝ) x =
        -(Real.cos ((halfLineEval u x + φ₀ x) + halfLineEval h x) -
          Real.cos (halfLineEval u x + φ₀ x) +
          Real.sin (halfLineEval u x + φ₀ x) * halfLineEval h x) * halfLineEval k x := by
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, huh, hu, hdd, W1p.halfLineEval_add,
        show halfLineEval u x + halfLineEval h x + φ₀ x =
          (halfLineEval u x + φ₀ x) + halfLineEval h x by ring]; ring
    rw [hdiff, abs_mul, abs_neg]
    have hhn : (halfLineEval h x) ^ 2 ≤ ‖h‖ ^ 2 := (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (abs_halfLineEval_le_norm h (mem_Ioi.mp hx0).le) 2)
    exact mul_le_mul_of_nonneg_right
      (((cos_taylor_sq_le (halfLineEval u x + φ₀ x) (halfLineEval h x)).trans hhn).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))) (abs_nonneg _)
  have hg_deriv : ∀ u : HalfLineH1, HasFDerivAt g (dg u) u := fun u ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨c, hc, fun {h} hh ↦ norm_lp_le_mul_norm_h1 _ h hc.le ?_⟩
    rw [dist_zero_right] at hh
    filter_upwards [ae_hl_iff.mp (Lp.coeFn_sub (g (u + h) - g u) (dg u h)),
      ae_hl_iff.mp (Lp.coeFn_sub (g (u + h)) (g u)),
      ae_hl_iff.mp (MemLp.coeFn_toLp (memLp_sin_sub_sin_halfLine' φ₀ hφ₀ (u + h))),
      ae_hl_iff.mp (MemLp.coeFn_toLp (memLp_sin_sub_sin_halfLine' φ₀ hφ₀ u)),
      bddMulHalfLineCLM_ae _ _ _ _ h, ae_restrict_mem measurableSet_Ioi]
      with x hs1 hs2 hguh hgu hdg hx0
    have hdiff : ((g (u + h) - g u - dg u h : HalfLineL2) : ℝ → ℝ) x =
        -(Real.sin ((halfLineEval u x + φ₀ x) + halfLineEval h x) -
          Real.sin (halfLineEval u x + φ₀ x) -
          Real.cos (halfLineEval u x + φ₀ x) * halfLineEval h x) := by
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply]
      change ((memLp_sin_sub_sin_halfLine' φ₀ hφ₀ (u + h)).toLp _ : ℝ → ℝ) x -
          ((memLp_sin_sub_sin_halfLine' φ₀ hφ₀ u).toLp _ : ℝ → ℝ) x -
          ((dg u h : HalfLineL2) : ℝ → ℝ) x = _
      rw [hguh, hgu, hdg, W1p.halfLineEval_add,
        show halfLineEval u x + halfLineEval h x + φ₀ x =
          (halfLineEval u x + φ₀ x) + halfLineEval h x by ring]; ring
    rw [hdiff, abs_neg]
    calc |Real.sin _ - Real.sin _ - _| ≤ (halfLineEval h x) ^ 2 :=
          sin_taylor_sq_le (halfLineEval u x + φ₀ x) (halfLineEval h x)
      _ = |halfLineEval h x| * |halfLineEval h x| := by rw [← sq_abs, sq]
      _ ≤ ‖h‖ * |halfLineEval h x| :=
          mul_le_mul_of_nonneg_right (abs_halfLineEval_le_norm h (mem_Ioi.mp hx0).le) (abs_nonneg _)
      _ ≤ c * |halfLineEval h x| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
  have h1 : ContDiff ℝ (1 : ℕ) dg :=
    (contDiff_succ_iff_hasFDerivAt (n := 0)).mpr ⟨ddg, contDiff_zero.mpr hddg_cont, hdg_deriv⟩
  exact (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr ⟨dg, h1, hg_deriv⟩

/-- `C²` regularity of `perturbedSineGordonNonlinearity` on `H¹(Y) × L²(Y)`. -/
theorem contDiff_perturbedSineGordonNonlinearity (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0))) :
    ContDiff ℝ 2 (perturbedSineGordonNonlinearity φ hφ) := by
  let proj1 : TricrystalEnergySpace →L[ℝ] TricrystalH1 :=
    (ContinuousLinearMap.fst ℝ TricrystalH1 TricrystalL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap
  let inj2 : TricrystalL2 →L[ℝ] TricrystalEnergySpace :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ TricrystalH1 TricrystalL2)
  let toL2 : (Fin 3 → HalfLineL2) →L[ℝ] TricrystalL2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ HalfLineL2)).symm.toContinuousLinearMap
  have hfact : perturbedSineGordonNonlinearity φ hφ = fun w ↦ inj2 (toL2 fun j ↦
      (memLp_sin_sub_sin_halfLine' (φ j) (hφ j) (proj1 w j)).toLp
        fun x ↦ Real.sin (φ j x) - Real.sin (halfLineEval (proj1 w j) x + φ j x)) := by
    ext1 w; apply WithLp.ofLp_injective 2
    refine Prod.ext (perturbedSineGordonNonlinearity_fst φ hφ w) ?_
    ext j : 1; apply Lp.ext
    filter_upwards [ae_hl_iff.mpr (perturbedSineGordonNonlinearity_snd_ae φ hφ w j),
      MemLp.coeFn_toLp (memLp_sin_sub_sin_halfLine' (φ j) (hφ j) (proj1 w j))] with x h1 h2
    exact h1.trans h2.symm
  rw [hfact]
  exact inj2.contDiff.comp (toL2.contDiff.comp (contDiff_pi.mpr fun j ↦
    (contDiff_halfLineSineComp (φ j) (hφ j)).comp
      (((PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j).comp proj1).contDiff)))

/-- `C²` regularity of `sineGordonNonlinearity` on `H¹(Y) × L²(Y)`. -/
theorem contDiff_sineGordonNonlinearity : ContDiff ℝ 2 sineGordonNonlinearity := by
  let zeroFn : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
  let hz : ∀ j : Fin 3, AEStronglyMeasurable (zeroFn j) (volume.restrict (Ioi 0)) :=
    fun _ ↦ aestronglyMeasurable_const
  have heq : sineGordonNonlinearity = perturbedSineGordonNonlinearity zeroFn hz := by
    ext1 w; apply WithLp.ofLp_injective 2
    refine Prod.ext (by rw [sineGordonNonlinearity_fst, perturbedSineGordonNonlinearity_fst]) ?_
    ext j : 1; apply Lp.ext
    filter_upwards [ae_hl_iff.mpr (sineGordonNonlinearity_snd_ae w j),
      ae_hl_iff.mpr (perturbedSineGordonNonlinearity_snd_ae zeroFn hz w j)] with x h1 h2
    rw [h1, h2]; simp [zeroFn]
  rw [heq]; exact contDiff_perturbedSineGordonNonlinearity zeroFn hz

/-! ### 2. Half-Line Integration by Parts, Energy Form, and Semigroup Generation -/
/-! ### 3. Erratum #2 (`λ = 0`) and Kirchhoff Subspace Repair -/

/-- **Erratum #2 (domain inclusion & non-density at `λ = 0`)**: the domain `D(T_0) × H¹(Y)` of
`hamiltonianGenerator (tricrystalLaplacianExt c 0)` is contained in `energyZeroProductSubspace c`,
and when `∃ j, c j ≠ 0` it is not dense in `H¹(Y) × L²(Y)`. -/
theorem not_dense_hamiltonianGenerator_domain_zero (c : Fin 3 → ℝ) (hc : ∃ j, c j ≠ 0) :
    (hamiltonianGenerator (tricrystalLaplacianExt c 0)).domain ≤ energyZeroProductSubspace c ∧
      ¬ Dense ((hamiltonianGenerator (tricrystalLaplacianExt c 0)).domain :
        Set TricrystalEnergySpace) := by
  have hle : (hamiltonianGenerator (tricrystalLaplacianExt c 0)).domain ≤
      energyZeroProductSubspace c := by
    intro w hw
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff, tricrystalLaplacianExt_domain] at hw
    obtain ⟨uH2, huH2, huH2_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c 0 _).mp hw.1
    have hw_u : w.ofLp.1 = tricrystalH2ToH1CLM uH2 :=
      injective_tricrystalH1ToL2CLM ((tricrystalH1ToL2CLM_H2ToH1 uH2).symm ▸ huH2_eq.symm)
    rw [mem_energyZeroProductSubspace_iff, mem_energyZeroSubspace_iff, hw_u,
      sum_c_halfLineEval_H2, huH2.2.2, zero_mul]
  refine ⟨hle, fun hdense ↦ ?_⟩; obtain ⟨j₀, hj₀⟩ := hc
  let e₀ : HalfLineH1 :=
    Wkp.halfLineH2ToH1L (tricrystalExtHomogH2 (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero) 1 one_pos 0)
  have he₀ : halfLineEval e₀ 0 = 1 := by
    dsimp only [e₀]
    rw [← TauCeti.Wkp.halfLineH2Val_def]
    simpa only [one_mul, abs_one] using
      tricrystalExtHomogH2_val_zero (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero) 1 one_pos 0
  let w₀ : TricrystalEnergySpace :=
    WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ if j = j₀ then e₀ else 0, 0)
  have hw₀_mem : w₀ ∈ (energyZeroProductSubspace c).topologicalClosure := by
    have hmono := Submodule.topologicalClosure_mono hle
    rw [Submodule.dense_iff_topologicalClosure_eq_top.mp hdense, top_le_iff] at hmono
    rw [hmono]; exact Submodule.mem_top
  rw [(isClosed_energyZeroProductSubspace c).submodule_topologicalClosure_eq,
    mem_energyZeroProductSubspace_iff, mem_energyZeroSubspace_iff] at hw₀_mem
  have hsum : ∑ j : Fin 3, c j * halfLineEval (w₀.ofLp.1 j) 0 = c j₀ := by
    have hterm : ∀ j : Fin 3,
        c j * halfLineEval (w₀.ofLp.1 j) 0 = if j = j₀ then c j₀ else 0 := fun j ↦ by
      change c j * halfLineEval (if j = j₀ then e₀ else 0) 0 = _
      split_ifs with hj
      · subst hj; rw [he₀, mul_one]
      · rw [W1p.halfLineEval_zero, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hj₀ (hsum ▸ hw₀_mem)

/-- **Erratum #2 (no full-space `C₀`-semigroup at `λ = 0`)**: when `∃ j, c j ≠ 0`, `JE` at
`λ = 0` cannot generate any strongly continuous semigroup on `H¹(Y) × L²(Y)`. -/
theorem not_exists_semigroup_hamiltonianGenerator_zero (c : Fin 3 → ℝ) (hc : ∃ j, c j ≠ 0) :
    ¬ ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalLaplacianExt c 0) := by
  rintro ⟨S, hgen⟩
  have hdom : (S.domain : Set TricrystalEnergySpace) =
      ((hamiltonianGenerator (tricrystalLaplacianExt c 0)).domain : Set TricrystalEnergySpace) := by
    rw [← S.generator_domain, hgen]
  exact (not_dense_hamiltonianGenerator_domain_zero c hc).2 (hdom ▸ S.dense_domain)

/-- **Erratum #2 (no full-space linearized `C₀`-semigroup at `λ = 0`)**: for any bounded potential
`V` and `∃ j, c j ≠ 0`, `J E` at `λ = 0` cannot generate a `C₀`-semigroup on `H¹(Y) × L²(Y)`. -/
theorem not_exists_linearizedSineGordonSemigroup_zero (c : Fin 3 → ℝ) (hc : ∃ j, c j ≠ 0)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    ¬ ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c 0 V hVm hVb) := by
  rintro ⟨S, hgen⟩
  have hdom : (S.domain : Set TricrystalEnergySpace) =
      ((hamiltonianGenerator (tricrystalLaplacianExt c 0)).domain : Set TricrystalEnergySpace) := by
    rw [← S.generator_domain, hgen, hamiltonianGenerator_domain, hamiltonianGenerator_domain,
      tricrystalSchrodingerOp_domain, tricrystalLaplacianExt_domain]
  exact (not_dense_hamiltonianGenerator_domain_zero c hc).2 (hdom ▸ S.dense_domain)

/-- **Erratum #2 (Quantified disproof of `Proposition \ref{coro1}` at `λ = 0`)**: the unrestricted
claim that `J \mathcal{E}` (`hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)`)
generates a `C₀`-semigroup on `H¹(Y) × L²(Y)` for every `lam : ℝ` under `∀ j, 0 < c j` is false
(witnessed at `c := fun _ ↦ 1`, `lam = 0`, `V = 0`). -/
theorem proposition_coro1_disproof :
    ¬ (∀ (c : Fin 3 → ℝ), (∀ j, 0 < c j) → ∀ (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
      (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
      (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C),
      ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
        S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)) := by
  intro hall
  let c : Fin 3 → ℝ := fun _ ↦ 1
  let V : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
  let hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)) :=
    fun _ ↦ aestronglyMeasurable_const
  let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C :=
    fun _ ↦ ⟨0, Eventually.of_forall fun _ ↦ by simp [V]⟩
  exact not_exists_linearizedSineGordonSemigroup_zero c ⟨0, one_ne_zero⟩ V hVm hVb
    (hall c (fun _ ↦ one_pos) 0 V hVm hVb)

/-- **Erratum #2 (Quantified disproof of `Theorem \ref{well3}` proof item 1 at `λ = 0`)**: the
unrestricted claim that `J E` (`hamiltonianGenerator (tricrystalLaplacianExt c lam)`) generates a
`C₀`-semigroup on `H¹(Y) × L²(Y)` for every `lam : ℝ` under `∀ j, 0 < c j` is false (witnessed
at `c := fun _ ↦ 1` and `lam = 0`). -/
theorem theorem_well3_semigroup_disproof :
    ¬ (∀ (c : Fin 3 → ℝ), (∀ j, 0 < c j) → ∀ (lam : ℝ),
      ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
        S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) := by
  intro hall
  let c : Fin 3 → ℝ := fun _ ↦ 1
  exact not_exists_semigroup_hamiltonianGenerator_zero c ⟨0, one_ne_zero⟩
    (hall c (fun _ ↦ one_pos) 0)

/-! ### 4. Theorem `\ref{well3}`, Proposition `\ref{coro1}`, and Symmetric Invariance -/

private lemma freeSemigroup_wellPosed (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ)
    (hlam : lam ≠ 0) {F : TricrystalEnergySpace → TricrystalEnergySpace}
    (hFlip : ∀ w₁ w₂, ‖F w₁ - F w₂‖ ≤ 1 * ‖w₁ - w₂‖) (hFcd : ContDiff ℝ 2 F) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
      (∀ (Ψ : TricrystalEnergySpace) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → TricrystalEnergySpace,
          FractionalEvolution.IsSemilinearMildSolutionOn S F Ψ T w ∧
          ∀ w' : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S F Ψ T w' → EqOn w' w (Icc 0 T)) ∧
      (∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀),
        ContDiff ℝ 2 (semilinearMildSolutionMap S zero_le_one hFlip hT₀)) := by
  obtain ⟨S, hS⟩ := exists_freeSineGordonSemigroup_of_ne_zero c hc lam hlam
  refine ⟨S, hS, fun Ψ {T} hT ↦ ?_, fun {T₀} hT₀ ↦
    contDiff_semilinearMildSolutionMap S zero_le_one hFlip hFcd hT₀⟩
  obtain ⟨w, hw⟩ := exists_semilinear_mild_solution_global S zero_le_one hFlip Ψ hT
  exact ⟨w, hw, fun w' hw' t ht ↦
    (semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip hT hw' ⟨t, ht⟩).symm.trans
      (semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip hT hw ⟨t, ht⟩)⟩

/-- **Theorem `\ref{well3}` (`λ ≠ 0`)**: global well-posedness in `H¹(Y) × L²(Y)` and `C²`
regularity of the data-to-solution map for the sine-Gordon equation `\eqref{stat1}`. -/
theorem sineGordon_wellPosed_and_contDiff (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
      (∀ (Ψ : TricrystalEnergySpace) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → TricrystalEnergySpace,
          FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity Ψ T w ∧
          ∀ w' : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity Ψ T w' →
            EqOn w' w (Icc 0 T)) ∧
      (∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀),
        ContDiff ℝ 2 (semilinearMildSolutionMap S zero_le_one sineGordonNonlinearity_lipschitz
          hT₀)) :=
  freeSemigroup_wellPosed c hc lam hlam sineGordonNonlinearity_lipschitz
    contDiff_sineGordonNonlinearity

/-- Global well-posedness and `C²` data-to-solution regularity for the perturbed sine-Gordon
system `\eqref{akmodel}` (`λ ≠ 0`). -/
theorem perturbedSineGordon_wellPosed_and_contDiff (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0))) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
      (∀ (Ψ : TricrystalEnergySpace) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → TricrystalEnergySpace,
          FractionalEvolution.IsSemilinearMildSolutionOn S
            (perturbedSineGordonNonlinearity φ hφ) Ψ T w ∧
          ∀ w' : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S
              (perturbedSineGordonNonlinearity φ hφ) Ψ T w' →
            EqOn w' w (Icc 0 T)) ∧
      (∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀),
        ContDiff ℝ 2 (semilinearMildSolutionMap S zero_le_one
          (perturbedSineGordonNonlinearity_lipschitz φ hφ) hT₀)) :=
  freeSemigroup_wellPosed c hc lam hlam (perturbedSineGordonNonlinearity_lipschitz φ hφ)
    (contDiff_perturbedSineGordonNonlinearity φ hφ)

/-- **Erratum #2 well-posedness repair (`λ = 0`)**: global mild well-posedness and `C²`
data-to-solution regularity for the Kirchhoff sine-Gordon equation on `E₀(Y) × L²(Y)`. -/
theorem sineGordon_zero_subspace_wellPosed_and_contDiff (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    let W := energyZeroProductSubspace c
    let F_W : W → W := fun w ↦ ⟨sineGordonNonlinearity (w : TricrystalEnergySpace), by
      rw [mem_energyZeroProductSubspace_iff, sineGordonNonlinearity_fst]
      exact (energyZeroSubspace c).zero_mem⟩
    ∃ S : StronglyContinuousSemigroup W,
      S.generator = hamiltonianPart (tricrystalLaplacianExt c 0) W ∧
      (∀ w₁ w₂ : W, ‖F_W w₁ - F_W w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
      ContDiff ℝ 2 F_W ∧
      (∀ (Ψ : W) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → W,
          FractionalEvolution.IsSemilinearMildSolutionOn S F_W Ψ T w ∧
          ∀ w' : ℝ → W,
            FractionalEvolution.IsSemilinearMildSolutionOn S F_W Ψ T w' → EqOn w' w (Icc 0 T)) := by
  dsimp only
  let W := energyZeroProductSubspace c
  let F_W : W → W := fun w ↦ ⟨sineGordonNonlinearity (w : TricrystalEnergySpace), by
    rw [mem_energyZeroProductSubspace_iff, sineGordonNonlinearity_fst]
    exact (energyZeroSubspace c).zero_mem⟩
  have : CompleteSpace W := (isClosed_energyZeroProductSubspace c).completeSpace_coe
  obtain ⟨S, hS⟩ := exists_freeSineGordonSemigroup_zero_subspace c hc
  have hFlip : ∀ w₁ w₂ : W, ‖F_W w₁ - F_W w₂‖ ≤ 1 * ‖w₁ - w₂‖ := fun w₁ w₂ ↦
    sineGordonNonlinearity_lipschitz (w₁ : TricrystalEnergySpace) (w₂ : TricrystalEnergySpace)
  let inj0 : TricrystalL2 →L[ℝ] W :=
    { toFun := fun v ↦ ⟨WithLp.toLp 2 (0, v), by
        rw [mem_energyZeroProductSubspace_iff]; exact (energyZeroSubspace c).zero_mem⟩
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      cont := Continuous.subtype_mk
        ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
        fun v ↦ by rw [mem_energyZeroProductSubspace_iff]; exact (energyZeroSubspace c).zero_mem }
  let sndCLM : TricrystalEnergySpace →L[ℝ] TricrystalL2 :=
    (ContinuousLinearMap.snd ℝ TricrystalH1 TricrystalL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap
  have hfact : F_W = fun w ↦ inj0 (sndCLM (sineGordonNonlinearity (W.subtypeL w))) := by
    ext1 w; apply Subtype.ext; apply WithLp.ofLp_injective 2
    exact Prod.ext (sineGordonNonlinearity_fst _) rfl
  have hF_cd : ContDiff ℝ 2 F_W := by
    rw [hfact]
    exact inj0.contDiff.comp (sndCLM.contDiff.comp
      (contDiff_sineGordonNonlinearity.comp W.subtypeL.contDiff))
  refine ⟨S, hS, hFlip, hF_cd, fun Ψ {T} hT ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_semilinear_mild_solution_global S zero_le_one hFlip Ψ hT
  exact ⟨w, hw, fun w' hw' t ht ↦
    (semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip hT hw' ⟨t, ht⟩).symm.trans
      (semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip hT hw ⟨t, ht⟩)⟩

/-- **Erratum #2 well-posedness repair for the perturbed system (`λ = 0`)**: global mild
well-posedness and `C²` nonlinearity regularity for the perturbed Kirchhoff sine-Gordon equation
`\eqref{akmodel}` on `E₀(Y) × L²(Y)`. -/
theorem perturbedSineGordon_zero_subspace_wellPosed_and_contDiff (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0))) :
    let W := energyZeroProductSubspace c
    let F_W : W → W := fun w ↦ ⟨perturbedSineGordonNonlinearity φ hφ (w : TricrystalEnergySpace), by
      rw [mem_energyZeroProductSubspace_iff, perturbedSineGordonNonlinearity_fst]
      exact (energyZeroSubspace c).zero_mem⟩
    ∃ S : StronglyContinuousSemigroup W,
      S.generator = hamiltonianPart (tricrystalLaplacianExt c 0) W ∧
      (∀ w₁ w₂ : W, ‖F_W w₁ - F_W w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
      ContDiff ℝ 2 F_W ∧
      (∀ (Ψ : W) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → W,
          FractionalEvolution.IsSemilinearMildSolutionOn S F_W Ψ T w ∧
          ∀ w' : ℝ → W,
            FractionalEvolution.IsSemilinearMildSolutionOn S F_W Ψ T w' → EqOn w' w (Icc 0 T)) := by
  dsimp only
  let W := energyZeroProductSubspace c
  let F_W : W → W := fun w ↦ ⟨perturbedSineGordonNonlinearity φ hφ (w : TricrystalEnergySpace), by
    rw [mem_energyZeroProductSubspace_iff, perturbedSineGordonNonlinearity_fst]
    exact (energyZeroSubspace c).zero_mem⟩
  have : CompleteSpace W := (isClosed_energyZeroProductSubspace c).completeSpace_coe
  obtain ⟨S, hS⟩ := exists_freeSineGordonSemigroup_zero_subspace c hc
  have hFlip : ∀ w₁ w₂ : W, ‖F_W w₁ - F_W w₂‖ ≤ 1 * ‖w₁ - w₂‖ := fun w₁ w₂ ↦
    perturbedSineGordonNonlinearity_lipschitz φ hφ
      (w₁ : TricrystalEnergySpace) (w₂ : TricrystalEnergySpace)
  let inj0 : TricrystalL2 →L[ℝ] W :=
    { toFun := fun v ↦ ⟨WithLp.toLp 2 (0, v), by
        rw [mem_energyZeroProductSubspace_iff]; exact (energyZeroSubspace c).zero_mem⟩
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      cont := Continuous.subtype_mk
        ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
        fun v ↦ by rw [mem_energyZeroProductSubspace_iff]; exact (energyZeroSubspace c).zero_mem }
  let sndCLM : TricrystalEnergySpace →L[ℝ] TricrystalL2 :=
    (ContinuousLinearMap.snd ℝ TricrystalH1 TricrystalL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap
  have hfact : F_W =
    fun w ↦ inj0 (sndCLM (perturbedSineGordonNonlinearity φ hφ (W.subtypeL w))) := by
    ext1 w; apply Subtype.ext; apply WithLp.ofLp_injective 2
    exact Prod.ext (perturbedSineGordonNonlinearity_fst φ hφ _) rfl
  have hF_cd : ContDiff ℝ 2 F_W := by
    rw [hfact]
    exact inj0.contDiff.comp (sndCLM.contDiff.comp
      ((contDiff_perturbedSineGordonNonlinearity φ hφ).comp W.subtypeL.contDiff))
  refine ⟨S, hS, hFlip, hF_cd, fun Ψ {T} hT ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_semilinear_mild_solution_global S zero_le_one hFlip Ψ hT
  exact ⟨w, hw, fun w' hw' t ht ↦
    (semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip hT hw' ⟨t, ht⟩).symm.trans
      (semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip hT hw ⟨t, ht⟩)⟩

/-- **Proposition `\ref{coro1}` (`λ ≠ 0`)**: for `c_j ≠ 0`, `λ ≠ 0`, and any bounded measurable
potential `V`, the linearized Hamiltonian operator `J E`
(`hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)`) generates a strongly
continuous semigroup on `H¹(Y) × L²(Y)`. -/
theorem exists_linearizedSineGordonSemigroup (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb) := by
  obtain ⟨S_free, hS_free⟩ := exists_freeSineGordonSemigroup_of_ne_zero c hc lam hlam
  obtain ⟨om, M, hb⟩ := S_free.existsGrowthBound
  obtain ⟨S, hS_gen, _⟩ := S_free.exists_generator_eq_vadd hb (hamiltonianPotentialCLM V hVm hVb)
  exact ⟨S, by rw [hS_gen, hS_free, ← hamiltonianGenerator_schrodinger_eq_vadd]⟩

private lemma contDiffOn_one_of_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {u u' : ℝ → X}
    (hu' : ContinuousOn u' s) (hderiv : ∀ t ∈ s, HasDerivWithinAt u (u' t) s t) :
    ContDiffOn ℝ 1 u s :=
  (contDiffOn_one_iff_derivWithin hs).mpr
    ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
      hu'.congr fun t ht ↦ (hderiv t ht).derivWithin (hs t ht)⟩

private lemma tendsto_inv_smul_integral_duhamel {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {g : ℝ → X} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun h : ℝ ↦ (1 / h) • ∫ s in Ioc 0 h, S.realOperator (h - s) (g s))
      (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨om, M, hb⟩ := S.existsGrowthBound
  set CS : ℝ := M * Real.exp (max om 0 * 1)
  have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hg 0 (left_mem_Icc.mpr zero_le_one)) (ε / (4 * (CS + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hS_ball⟩ := Metric.continuousAt_iff.mp
    (S.realOperator_continuousAt_zero (g 0)) (ε / 4) (by positivity)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun h hh_pos hh_lt ↦ ?_⟩
  have hh0 : (0 : ℝ) < h := hh_pos
  have hh_abs : h < min 1 (min δ₁ δ₂) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hh0] using hh_lt
  have hh1 : h < 1 := lt_of_lt_of_le hh_abs (min_le_left _ _)
  have hhδ₁ : h < δ₁ := lt_of_lt_of_le hh_abs ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ₂ : h < δ₂ := lt_of_lt_of_le hh_abs ((min_le_right _ _).trans (min_le_right _ _))
  have hint1 : IntegrableOn (fun s ↦ S.realOperator (h - s) (g s)) (Ioc 0 h) volume :=
    ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hg.mono (Icc_subset_Icc_right hh1.le))).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun _ : ℝ ↦ g 0) (Ioc 0 h) volume :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hconst : ∫ _ in Ioc (0 : ℝ) h, g 0 = h • g 0 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hh0.le, sub_zero]
  have hdiff : (1 / h) • (∫ s in Ioc 0 h, S.realOperator (h - s) (g s)) - g 0 =
      (1 / h) • ∫ s in Ioc 0 h, (S.realOperator (h - s) (g s) - g 0) := by
    rw [integral_sub hint1 hint2, hconst, smul_sub, smul_smul, one_div_mul_cancel hh0.ne',
      one_smul]
  have hpt : ∀ s ∈ Ioc (0 : ℝ) h, ‖S.realOperator (h - s) (g s) - g 0‖ ≤ ε / 2 := fun s hs ↦ by
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hh1.le⟩
    have hds : dist s 0 < δ₁ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hs.1] using hs.2.trans_lt hhδ₁
    have hg_lt : ‖g s - g 0‖ < ε / (4 * (CS + 1)) := by
      simpa only [dist_eq_norm] using hg_ball hs_icc hds
    have hS_norm : ‖S.realOperator (h - s)‖ ≤ CS :=
      hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, hh1])
    have hdr : dist (h - s) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      linarith [hs.1, hhδ₂]
    have hS0_lt : ‖S.realOperator (h - s) (g 0) - g 0‖ < ε / 4 := by
      have h := hS_ball hdr
      rwa [S.realOperator_zero_apply, dist_eq_norm] at h
    have hsplit : S.realOperator (h - s) (g s) - g 0 =
        S.realOperator (h - s) (g s - g 0) + (S.realOperator (h - s) (g 0) - g 0) := by
      rw [map_sub, sub_add_sub_cancel]
    have hterm1 : ‖S.realOperator (h - s) (g s - g 0)‖ ≤ ε / 4 := by
      calc ‖S.realOperator (h - s) (g s - g 0)‖
          ≤ ‖S.realOperator (h - s)‖ * ‖g s - g 0‖ := (S.realOperator _).le_opNorm _
        _ ≤ CS * (ε / (4 * (CS + 1))) :=
            mul_le_mul hS_norm hg_lt.le (norm_nonneg _) hCS
        _ = (CS / (CS + 1)) * (ε / 4) := by
            have hCS1 : CS + 1 ≠ 0 := by positivity
            field_simp
        _ ≤ 1 * (ε / 4) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
              (by positivity)
        _ = ε / 4 := one_mul _
    calc ‖S.realOperator (h - s) (g s) - g 0‖
        ≤ ‖S.realOperator (h - s) (g s - g 0)‖ + ‖S.realOperator (h - s) (g 0) - g 0‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hterm1 hS0_lt.le
      _ = ε / 2 := by ring
  have hint_norm : ‖∫ s in Ioc 0 h, (S.realOperator (h - s) (g s) - g 0)‖ ≤ (ε / 2) * h := by
    have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hpt
    rwa [Real.volume_real_Ioc_of_le hh0.le, sub_zero] at hbd
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hh0.le)]
  calc (1 / h) * ‖∫ s in Ioc 0 h, (S.realOperator (h - s) (g s) - g 0)‖
      ≤ (1 / h) * ((ε / 2) * h) :=
        mul_le_mul_of_nonneg_left hint_norm (one_div_nonneg.mpr hh0.le)
    _ = ε / 2 := by field_simp [hh0.ne']
    _ < ε := by linarith

private lemma semilinearMildSolution_classical_on_Icc_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) {F : X → X}
    (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ 1 * ‖x - y‖) (hFcd : ContDiff ℝ 2 F)
    {Ψ : X} (hΨ : Ψ ∈ S.generator.domain) {U : ℝ → X}
    (hU3 : FractionalEvolution.IsSemilinearMildSolutionOn S F Ψ 3 U) :
    ContDiffOn ℝ 1 U (Icc 0 1) ∧ ∀ t ∈ Icc 0 1, U t ∈ S.generator.domain := by
  have hF : Continuous F := hFcd.continuous
  have hU0 : U 0 = Ψ := hU3.apply_zero (by norm_num)
  let f_ext : ℝ → X := fun s ↦ F (U (min (max s 0) 3))
  have hf_ext_cont : Continuous f_ext :=
    hF.comp (hU3.continuousOn.comp_continuous
      ((continuous_id.max continuous_const).min continuous_const)
      fun s ↦ ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩)
  have hU_du : ∀ r ∈ Icc (0 : ℝ) 3, U r = S.duhamel f_ext Ψ r := fun r hr ↦ by
    rw [hU3.eq_integral hr, S.duhamel_eq_add_intervalIntegral f_ext Ψ hr.1]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hs3 : s ∈ Icc (0 : ℝ) 3 := ⟨hs.1, hs.2.trans hr.2⟩
    simp only [f_ext, max_eq_left hs3.1, min_eq_left hs3.2]
  have hΨ_dom : Ψ ∈ S.domain := S.generator_domain ▸ hΨ
  have h_orb0 : HasDerivWithinAt (fun s : ℝ ↦ S.realOperator s Ψ)
      (S.generator ⟨Ψ, hΨ⟩) (Ioi 0) 0 :=
    (S.realOperator_hasDerivWithinAt_zero ⟨Ψ, hΨ_dom⟩).Ioi_of_Ici
  have h_slope_orb : Tendsto (slope (fun s : ℝ ↦ S.realOperator s Ψ) 0)
      (𝓝[>] 0) (𝓝 (S.generator ⟨Ψ, hΨ⟩)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp h_orb0
  have h_int0 : Tendsto
      (fun h : ℝ ↦ (1 / h) • ∫ s in Ioc 0 h, S.realOperator (h - s) (F (U s)))
      (𝓝[>] 0) (𝓝 (F Ψ)) := by
    have hg_cont : ContinuousOn (fun s ↦ F (U s)) (Icc 0 1) :=
      hF.comp_continuousOn (hU3.continuousOn.mono (Icc_subset_Icc_right (by norm_num)))
    simpa only [hU0] using tendsto_inv_smul_integral_duhamel S hg_cont
  have hU_right0 : HasDerivWithinAt U (S.generator ⟨Ψ, hΨ⟩ + F Ψ) (Ici 0) 0 := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici,
      hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)]
    refine (h_slope_orb.add h_int0).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    have hh3 : h ∈ Icc (0 : ℝ) 3 := ⟨hh.1.le, hh.2.le.trans (by norm_num)⟩
    simp only [slope_def_module, sub_zero, inv_eq_one_div, S.realOperator_zero_apply, hU0]
    rw [hU3.eq_integral hh3, intervalIntegral.integral_of_le hh.1.le,
      add_sub_right_comm, smul_add]
  let Φ₂ := semilinearMildSolutionMap S zero_le_one hFlip (by norm_num : (0 : ℝ) ≤ 2)
  have h_cocycle : ∀ h ∈ Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) 2, Φ₂ (U h) t = U (t.1 + h) := by
    intro h hh t
    let Vh : ℝ → X := fun s ↦ U (s + h)
    have hVh : FractionalEvolution.IsSemilinearMildSolutionOn S F (U h) 2 Vh := by
      rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
      refine ⟨hU3.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1, hh.1], by linarith [hs.2, hh.2]⟩, fun s hs ↦ ?_⟩
      have hh3 : h ∈ Icc (0 : ℝ) 3 := ⟨hh.1, hh.2.trans (by norm_num)⟩
      have hhs3 : h + s ∈ Icc (0 : ℝ) 3 :=
        ⟨by linarith [hh.1, hs.1], by linarith [hh.2, hs.2]⟩
      have hdu := S.duhamel_add_right hf_ext_cont.continuousOn Ψ hh.1 hs.1
      rw [← hU_du h hh3, ← hU_du (h + s) hhs3, add_comm h s] at hdu
      rw [show Vh s = U (s + h) from rfl, hdu, intervalIntegral.integral_of_le hs.1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hhr3 : h + r ∈ Icc (0 : ℝ) 3 :=
        ⟨by linarith [hh.1, hr.1], by linarith [hh.2, hr.2, hs.2]⟩
      simp only [Vh, f_ext, add_comm r h, max_eq_left hhr3.1, min_eq_left hhr3.2]
    exact semilinearMildSolutionMap_eq_of_isMild S zero_le_one hFlip
      (by norm_num : (0 : ℝ) ≤ 2) hVh t
  have hΦ₂_cd : ContDiff ℝ 2 Φ₂ :=
    contDiff_semilinearMildSolutionMap S zero_le_one hFlip hFcd (by norm_num : (0 : ℝ) ≤ 2)
  have hΦ₂_deriv : HasFDerivAt Φ₂ (fderiv ℝ Φ₂ Ψ) Ψ :=
    (hΦ₂_cd.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) Ψ).hasFDerivAt
  set v₀ : X := S.generator ⟨Ψ, hΨ⟩ + F Ψ
  set W_map : C(Icc (0 : ℝ) 2, X) := fderiv ℝ Φ₂ Ψ v₀
  let W : ℝ → X := fun t ↦
    W_map ⟨min (max t 0) 2, ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩⟩
  have hW_cont : Continuous W :=
    W_map.continuous.comp
      (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)
  have hU_right : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (W t) (Ioi t) t := by
    intro t ht
    have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    let ev : C(Icc (0 : ℝ) 2, X) →L[ℝ] X :=
      LinearMap.mkContinuous
        { toFun := fun g ↦ g ⟨t, ht2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun g ↦ by rw [one_mul]; exact g.norm_coe_le_norm ⟨t, ht2⟩
    have hcomp_deriv : HasDerivWithinAt (fun h : ℝ ↦ ev (Φ₂ (U h))) (W t) (Ici 0) 0 := by
      have hfd : HasFDerivAt (fun x : X ↦ ev (Φ₂ x)) (ev.comp (fderiv ℝ Φ₂ Ψ)) Ψ :=
        ev.hasFDerivAt.comp Ψ hΦ₂_deriv
      have hd := hfd.comp_hasDerivWithinAt_of_eq 0 hU_right0 hU0.symm
      have hev_eq : (ev.comp (fderiv ℝ Φ₂ Ψ)) v₀ = W t := by
        simp only [ContinuousLinearMap.comp_apply, ev, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, W, W_map, max_eq_left ht2.1, min_eq_left ht2.2]
      exact hev_eq ▸ hd
    have hshift_deriv : HasDerivWithinAt (fun h : ℝ ↦ U (t + h)) (W t) (Ioi 0) 0 := by
      refine hcomp_deriv.Ioi_of_Ici.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        exact (h_cocycle h ⟨hh.1.le, hh.2.le⟩ ⟨t, ht2⟩).symm
      · change U (t + 0) = (Φ₂ (U 0)) ⟨t, ht2⟩
        simpa only [add_zero, hU0] using
          (h_cocycle 0 (left_mem_Icc.mpr zero_le_one) ⟨t, ht2⟩).symm
    have h_sub : HasDerivWithinAt (fun s : ℝ ↦ s - t) 1 (Ioi t) t :=
      ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
    have h_comp := hshift_deriv.scomp_of_eq t h_sub
      (fun s (hs : t < s) ↦ sub_pos.mpr hs) (sub_self t).symm
    simpa only [Function.comp_def, add_sub_cancel, one_smul] using h_comp
  have hU_eq_int : ∀ t ∈ Icc (0 : ℝ) 1, U t = U 0 + ∫ s in (0 : ℝ)..t, W s := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hU3.continuousOn.mono (Icc_subset_Icc_right (ht.2.trans (by norm_num))))
      (fun s hs ↦ hU_right s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      (hW_cont.intervalIntegrable 0 t)
    rw [hftc, add_sub_cancel]
  have hU_deriv_Icc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (W t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have hint : HasDerivWithinAt (fun r : ℝ ↦ U 0 + ∫ s in (0 : ℝ)..r, W s)
          (W t) (Icc (0 : ℝ) 1) t :=
        ((hW_cont.integral_hasStrictDerivAt (0 : ℝ) t).hasDerivAt.const_add
          (U 0)).hasDerivWithinAt
      exact hint.congr (fun s hs ↦ hU_eq_int s hs) (hU_eq_int t ht)
  have hU_cd1 : ContDiffOn ℝ 1 U (Icc (0 : ℝ) 1) :=
    contDiffOn_one_of_hasDerivWithinAt (uniqueDiffOn_Icc zero_lt_one)
      hW_cont.continuousOn hU_deriv_Icc
  refine ⟨hU_cd1, fun t ht ↦ ?_⟩
  rw [S.generator_domain, S.mem_domain_iff_tendsto]
  refine ⟨W t - F (U t), ?_⟩
  have h_add : HasDerivWithinAt (fun h : ℝ ↦ t + h) 1 (Ioi 0) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add t).hasDerivWithinAt
  have h_t0 : HasDerivWithinAt (fun h : ℝ ↦ U (t + h)) (W t) (Ioi 0) 0 := by
    have hc := (hU_right t ht).scomp_of_eq (0 : ℝ) h_add
      (fun h (hh : 0 < h) ↦ lt_add_of_pos_right t hh) (add_zero t).symm
    simpa only [Function.comp_def, add_zero, one_smul] using hc
  have h_lim1 : Tendsto (fun h : ℝ ↦ (1 / h) • (U (t + h) - U t)) (𝓝[>] 0) (𝓝 (W t)) := by
    have h_sl := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp h_t0
    refine h_sl.congr fun h ↦ ?_
    simp only [slope_def_module, sub_zero, add_zero, inv_eq_one_div]
  have h_lim2 : Tendsto
      (fun h : ℝ ↦ (1 / h) • ∫ s in Ioc 0 h, S.realOperator (h - s) (F (U (t + s))))
      (𝓝[>] 0) (𝓝 (F (U t))) := by
    have hg_cont : ContinuousOn (fun s ↦ F (U (t + s))) (Icc 0 1) :=
      hF.comp_continuousOn (hU3.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩)
    simpa only [add_zero] using tendsto_inv_smul_integral_duhamel S hg_cont
  refine (h_lim1.sub h_lim2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have ht3 : t ∈ Icc (0 : ℝ) 3 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hth3 : t + h ∈ Icc (0 : ℝ) 3 := ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩
  have hdu := S.duhamel_add_right hf_ext_cont.continuousOn Ψ ht.1 hh.1.le
  rw [← hU_du t ht3, ← hU_du (t + h) hth3] at hdu
  have hint_eq : (∫ s in Ioc 0 h, S.realOperator (h - s) (f_ext (t + s))) =
      ∫ s in Ioc 0 h, S.realOperator (h - s) (F (U (t + s))) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hts3 : t + s ∈ Icc (0 : ℝ) 3 := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2, hh.2]⟩
    simp only [f_ext, max_eq_left hts3.1, min_eq_left hts3.2]
  rw [hdu, hint_eq, add_sub_right_comm, smul_add, add_sub_cancel_right]

private lemma eqOn_realOperator_of_mild_on_Icc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) (Ψ : X)
    {T : ℝ} (hT : 0 ≤ T) {W : ℝ → X} (hW_cont : ContinuousOn W (Icc 0 T)) (hW0 : W 0 = Ψ)
    (hW_int : ∀ t ∈ Icc 0 T, ∃ hwt : (∫ s in Ioc 0 t, W s) ∈ S.generator.domain,
      S.generator ⟨∫ s in Ioc 0 t, W s, hwt⟩ = W t - Ψ) :
    EqOn W (fun t ↦ S.realOperator t Ψ) (Icc 0 T) := by
  let W_ext : ℝ → X := fun t ↦ W (min t T) + S.realOperator (max (t - T) 0) (W T) - W T
  have hW_ext_Icc : ∀ t ∈ Icc 0 T, W_ext t = W t := fun t ht ↦ by
    have hle : t - T ≤ 0 := sub_nonpos.mpr ht.2
    simp only [W_ext, min_eq_left ht.2, max_eq_right hle, S.realOperator_zero_apply,
      add_sub_cancel_right]
  have hW_ext_ge : ∀ t : ℝ, T ≤ t → W_ext t = S.realOperator (t - T) (W T) := fun t ht ↦ by
    have hge : 0 ≤ t - T := sub_nonneg.mpr ht
    simp only [W_ext, min_eq_right ht, max_eq_left hge, add_sub_cancel_left]
  have hW_ext_cont : ContinuousOn W_ext (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ W (min t T)) (Ici 0) :=
      hW_cont.comp (continuous_id.min continuous_const).continuousOn
        fun t ht ↦ ⟨le_min ht hT, min_le_right _ _⟩
    have h2 : ContinuousOn (fun t : ℝ ↦ S.realOperator (max (t - T) 0) (W T)) (Ici 0) :=
      ((S.continuous_realOperator_apply (W T)).comp
        ((continuous_id.sub continuous_const).max continuous_const)).continuousOn
    exact (h1.add h2).sub continuousOn_const
  have hW_ext_mild : IsMildSolution S.generator Ψ W_ext := by
    rw [isMildSolution_iff]
    refine ⟨inferInstance, hW_ext_cont, ?_, fun t ht ↦ ?_⟩
    · rw [hW_ext_Icc 0 (left_mem_Icc.mpr hT), hW0]
    · rcases le_or_gt t T with htT | htT
      · obtain ⟨hwt, hmap⟩ := hW_int t ⟨ht, htT⟩
        have hint : ∫ s in Ioc 0 t, W_ext s = ∫ s in Ioc 0 t, W s :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            hW_ext_Icc s ⟨hs.1.le, hs.2.trans htT⟩
        refine ⟨hint ▸ hwt, ?_⟩
        rw [hW_ext_Icc t ⟨ht, htT⟩, ← hmap]
        exact congrArg S.generator (Subtype.ext hint)
      · obtain ⟨hwt1, hmap1⟩ := hW_int T (right_mem_Icc.mpr hT)
        obtain ⟨hwt2, hmap2⟩ :=
          (isMildSolution_iff.mp (S.isMildSolution_realOperator (W T))).2.2.2
            (t - T) (sub_nonneg.mpr htT.le)
        have hiiv1 : IntervalIntegrable W_ext volume 0 T :=
          (hW_ext_cont.mono (uIcc_of_le hT ▸ Icc_subset_Ici_self)).intervalIntegrable
        have hiiv2 : IntervalIntegrable W_ext volume T t :=
          (hW_ext_cont.mono (uIcc_of_le htT.le ▸
            (Icc_subset_Icc_left hT).trans Icc_subset_Ici_self)).intervalIntegrable
        have hint1 : ∫ s in Ioc 0 T, W_ext s = ∫ s in Ioc 0 T, W s :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
            hW_ext_Icc s ⟨hs.1.le, hs.2⟩
        have hint2 : ∫ s in T..t, W_ext s = ∫ r in Ioc 0 (t - T), S.realOperator r (W T) := by
          have hcomp := intervalIntegral.integral_comp_add_right W_ext T (a := 0) (b := t - T)
          rw [zero_add, sub_add_cancel] at hcomp
          rw [← hcomp, intervalIntegral.integral_of_le (sub_nonneg.mpr htT.le)]
          exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
            simpa only [add_sub_cancel_right] using hW_ext_ge (r + T) (by linarith [hr.1])
        have hint_tot : ∫ s in Ioc 0 t, W_ext s =
            (∫ s in Ioc 0 T, W s) + ∫ r in Ioc 0 (t - T), S.realOperator r (W T) := by
          rw [← intervalIntegral.integral_of_le ht,
            ← intervalIntegral.integral_add_adjacent_intervals hiiv1 hiiv2,
            intervalIntegral.integral_of_le hT, hint1, hint2]
        have hdom_tot : (∫ s in Ioc 0 t, W_ext s) ∈ S.generator.domain :=
          hint_tot ▸ S.generator.domain.add_mem hwt1 hwt2
        refine ⟨hdom_tot, ?_⟩
        have hmk : (⟨∫ s in Ioc 0 t, W_ext s, hdom_tot⟩ : S.generator.domain) =
            ⟨∫ s in Ioc 0 T, W s, hwt1⟩ +
              ⟨∫ r in Ioc 0 (t - T), S.realOperator r (W T), hwt2⟩ := Subtype.ext hint_tot
        rw [hmk, S.generator.map_add, hmap1, hmap2, hW_ext_ge t htT.le]
        abel
  intro t ht
  rw [← hW_ext_Icc t ht]
  exact hW_ext_mild.unique (S.isMildSolution_realOperator Ψ) ht.1

/-- **Theorem `\ref{well3}` (`λ ≠ 0`, local well-posedness and `C²` data-to-solution map)**:
there exists a strongly continuous semigroup `S` on `H¹(Y) × L²(Y)` generated by
`hamiltonianGenerator (tricrystalLaplacianExt c lam)` such that for every `Ψ ∈ H¹(Y) × L²(Y)`:
(1) there exists `T > 0` and a unique mild solution `U` on `[0, T]` with `U 0 = Ψ`;
(2) for every `T₀ ∈ (0, T)`, the data-to-solution map `Ψ₀ ↦ U(Ψ₀) ∈ C([0, T₀], H¹(Y) × L²(Y))`
    is of class `C²` (`ContDiff ℝ 2`);
(3) if `Ψ ∈ D(J E)`, then `U` is a classical solution on `[0, T]` (`ContDiffOn ℝ 1 U (Icc 0 T)`
    and `∀ t ∈ Icc 0 T, U t ∈ S.generator.domain`). -/
theorem sineGordon_local_wellPosed (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
      ∀ Ψ : TricrystalEnergySpace,
        ∃ (T : ℝ) (_ : 0 < T) (U : ℝ → TricrystalEnergySpace),
          (FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity Ψ T U ∧
            U 0 = Ψ ∧
            ∀ V : ℝ → TricrystalEnergySpace,
              FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity Ψ T V →
              V 0 = Ψ → EqOn V U (Icc 0 T)) ∧
          (∀ T₀ : Ioo (0 : ℝ) T,
            ContDiff ℝ 2 (fun Ψ₀ : TricrystalEnergySpace ↦
              semilinearMildSolutionMap S zero_le_one sineGordonNonlinearity_lipschitz
                T₀.2.1.le Ψ₀)) ∧
          (Ψ ∈ S.generator.domain →
            ContDiffOn ℝ 1 U (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, U t ∈ S.generator.domain) := by
  obtain ⟨S, hS⟩ := exists_freeSineGordonSemigroup_of_ne_zero c hc lam hlam
  refine ⟨S, hS, fun Ψ ↦ ?_⟩
  obtain ⟨U, hU3⟩ := exists_semilinear_mild_solution_global S zero_le_one
    sineGordonNonlinearity_lipschitz Ψ (by norm_num : (0 : ℝ) ≤ 3)
  have hU1 : FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity Ψ 1 U :=
    hU3.mono (by norm_num : (1 : ℝ) ≤ 3)
  refine ⟨1, zero_lt_one, U, ⟨hU1, hU1.apply_zero zero_le_one, fun V hV _ t ht ↦
      (semilinearMildSolutionMap_eq_of_isMild S zero_le_one sineGordonNonlinearity_lipschitz
        zero_le_one hV ⟨t, ht⟩).symm.trans
        (semilinearMildSolutionMap_eq_of_isMild S zero_le_one sineGordonNonlinearity_lipschitz
          zero_le_one hU1 ⟨t, ht⟩)⟩,
    fun T₀ ↦ contDiff_semilinearMildSolutionMap S zero_le_one sineGordonNonlinearity_lipschitz
      contDiff_sineGordonNonlinearity T₀.2.1.le,
    fun hΨ ↦ semilinearMildSolution_classical_on_Icc_one S sineGordonNonlinearity_lipschitz
      contDiff_sineGordonNonlinearity hΨ hU3⟩

/-- **Proposition `\ref{coro1}` (`λ ≠ 0`, global mild and classical well-posedness)**: for
`c_j ≠ 0`, `λ ≠ 0`, and any bounded measurable potential `V`, `J E`
(`hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)`) generates a strongly
continuous semigroup `S` on `H¹(Y) × L²(Y)` whose orbits `U(t) = S(t) Ψ` are unique global
mild solutions on `[0, T]` for every `T ≥ 0` (and on `[0, ∞)`), and for `Ψ ∈ D(J E)` are
classical `C¹([0, ∞))` solutions satisfying `U'(t) = J E (U(t))` for all `t ≥ 0`. -/
theorem proposition_coro1_linearized_global_wellPosed (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb) ∧
      ∀ Ψ : TricrystalEnergySpace,
        let U : ℝ → TricrystalEnergySpace := fun t ↦ S.realOperator t Ψ
        ContinuousOn U (Ici 0) ∧
        U 0 = Ψ ∧
        IsMildSolution S.generator Ψ U ∧
        (∀ {T : ℝ}, 0 ≤ T →
          FractionalEvolution.IsSemilinearMildSolutionOn S 0 Ψ T U ∧
          (∀ W : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S 0 Ψ T W → EqOn W U (Icc 0 T)) ∧
          (∀ W : ℝ → TricrystalEnergySpace,
            ContinuousOn W (Icc 0 T) → W 0 = Ψ →
            (∀ t ∈ Icc 0 T, ∃ hwt : (∫ s in Ioc 0 t, W s) ∈ S.generator.domain,
              S.generator ⟨∫ s in Ioc 0 t, W s, hwt⟩ = W t - Ψ) →
            EqOn W U (Icc 0 T))) ∧
        (Ψ ∈ S.generator.domain →
          (∀ t : ℝ, 0 ≤ t →
            ∃ hut : U t ∈ S.generator.domain,
              HasDerivWithinAt U (S.generator ⟨U t, hut⟩) (Ici 0) t) ∧
          ContDiffOn ℝ 1 U (Ici 0)) := by
  obtain ⟨S, hS⟩ := exists_linearizedSineGordonSemigroup c hc lam hlam V hVm hVb
  refine ⟨S, hS, fun Ψ ↦ ?_⟩
  dsimp only
  refine ⟨S.realOperator_continuousOn_Ici Ψ, S.realOperator_zero_apply Ψ,
    S.isMildSolution_realOperator Ψ, fun {T} hT ↦ ?_, fun hΨ ↦ ?_⟩
  · refine ⟨FractionalEvolution.isSemilinearMildSolutionOn_iff.mpr
        ⟨(S.realOperator_continuousOn_Ici Ψ).mono Icc_subset_Ici_self, fun t _ ↦ by simp⟩,
      fun W hW t ht ↦ ?_,
      fun W hW_cont hW0 hW_int ↦ eqOn_realOperator_of_mild_on_Icc S Ψ hT hW_cont hW0 hW_int⟩
    simpa using hW.eq_integral ht
  · have hΨ_dom : Ψ ∈ S.domain := S.generator_domain ▸ hΨ
    refine ⟨fun t ht ↦ ⟨S.generator_domain ▸ S.realOperator_mem_domain hΨ_dom,
      S.realOperator_hasDerivWithinAt_Ici ⟨Ψ, hΨ_dom⟩ ht⟩, ?_⟩
    refine contDiffOn_one_of_hasDerivWithinAt (uniqueDiffOn_Ici 0)
      (S.realOperator_continuousOn_Ici (S.generator ⟨Ψ, hΨ⟩)) fun t ht ↦ ?_
    have hd := S.realOperator_hasDerivWithinAt_Ici ⟨Ψ, hΨ_dom⟩ ht
    rwa [S.realOperator_generator_map (s := t) ⟨Ψ, hΨ_dom⟩] at hd

/-- Unconditional joint non-degenerate witness for `sineGordon_local_wellPosed` and
`proposition_coro1_linearized_global_wellPosed` with `c := ![1, 2, 3]` and `lam := -1`,
exhibiting non-zero initial data `Ψ ≠ 0` in the generator domain of both semigroups. -/
theorem wellPosedness_nonempty_witness :
    let c : Fin 3 → ℝ := ![1, 2, 3]
    let lam : ℝ := -1
    let V : Fin 3 → ℝ → ℝ := fun _ _ ↦ 1
    let hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)) :=
      fun _ ↦ aestronglyMeasurable_const
    let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C :=
      fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ by norm_num⟩
    ∃ Ψ : TricrystalEnergySpace, Ψ ≠ 0 ∧
      (∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
        S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
        Ψ ∈ S.generator.domain ∧
        ∃ (T : ℝ) (_ : 0 < T) (U : ℝ → TricrystalEnergySpace),
          FractionalEvolution.IsSemilinearMildSolutionOn S sineGordonNonlinearity Ψ T U ∧
          U 0 = Ψ ∧
          ContDiffOn ℝ 1 U (Icc 0 T) ∧
          ∀ t ∈ Icc 0 T, U t ∈ S.generator.domain) ∧
      (∃ S_lin : StronglyContinuousSemigroup TricrystalEnergySpace,
        S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb) ∧
        Ψ ∈ S_lin.generator.domain ∧
        let U_lin : ℝ → TricrystalEnergySpace := fun t ↦ S_lin.realOperator t Ψ
        ContinuousOn U_lin (Ici 0) ∧
        U_lin 0 = Ψ ∧
        (∀ t : ℝ, 0 ≤ t →
          ∃ hut : U_lin t ∈ S_lin.generator.domain,
            HasDerivWithinAt U_lin (S_lin.generator ⟨U_lin t, hut⟩) (Ici 0) t) ∧
        ContDiffOn ℝ 1 U_lin (Ici 0)) := by
  intro c lam V hVm hVb
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = 2 := rfl
  have hc2 : c 2 = 3 := rfl
  have hc : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ by
    match j with
    | 0 => rw [hc0]; exact zero_lt_one.ne'
    | 1 => rw [hc1]; exact two_pos.ne'
    | 2 => rw [hc2]; exact three_pos.ne'
  have hlam : lam ≠ 0 := by norm_num [lam]
  obtain ⟨S, hS_gen, hS_wp⟩ := sineGordon_local_wellPosed c hc lam hlam
  obtain ⟨S_lin, hS_lin_gen, hS_lin_wp⟩ :=
    proposition_coro1_linearized_global_wellPosed c hc lam hlam V hVm hVb
  let uH2 : TricrystalH2 := tricrystalExtHomogH2 c hc 6 (by norm_num)
  have huH2_dom : InTricrystalDeltaPrimeDom c lam uH2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [tricrystalExtHomogH2_deriv_zero c hc 6 (by norm_num) 0,
        tricrystalExtHomogH2_deriv_zero c hc 6 (by norm_num) 1]
    · rw [tricrystalExtHomogH2_deriv_zero c hc 6 (by norm_num) 1,
        tricrystalExtHomogH2_deriv_zero c hc 6 (by norm_num) 2]
    · dsimp only [uH2]
      rw [Fin.sum_univ_three,
        tricrystalExtHomogH2_val_zero c hc 6 (by norm_num) 0,
        tricrystalExtHomogH2_val_zero c hc 6 (by norm_num) 1,
        tricrystalExtHomogH2_val_zero c hc 6 (by norm_num) 2,
        tricrystalExtHomogH2_deriv_zero c hc 6 (by norm_num) 0,
        hc0, hc1, hc2, show lam = -1 from rfl]
      norm_num
  let Ψ : TricrystalEnergySpace := WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, 0)
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have h1 : tricrystalH2ToH1CLM uH2 = 0 :=
      congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) h0
    have h2 : tricrystalH2ToL2CLM uH2 = 0 := by
      rw [← tricrystalH1ToL2CLM_H2ToH1, h1, map_zero]
    exact tricrystalExtHomogH2_ne_zero c hc 6 (by norm_num) h2
  have hΨ_dom_free : Ψ ∈ S.generator.domain := by
    rw [hS_gen, hamiltonianGenerator_domain, mem_energyOpDomain_iff, tricrystalLaplacianExt_domain]
    refine ⟨?_, Submodule.zero_mem _⟩
    change tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2) ∈ tricrystalDeltaPrimeDom c lam
    rw [tricrystalH1ToL2CLM_H2ToH1, mem_tricrystalDeltaPrimeDom_iff]
    exact ⟨uH2, huH2_dom, rfl⟩
  have hΨ_dom_lin : Ψ ∈ S_lin.generator.domain := by
    rw [hS_lin_gen, hamiltonianGenerator_domain, mem_energyOpDomain_iff,
      tricrystalSchrodingerOp_domain]
    refine ⟨?_, Submodule.zero_mem _⟩
    change tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2) ∈ tricrystalDeltaPrimeDom c lam
    rw [tricrystalH1ToL2CLM_H2ToH1, mem_tricrystalDeltaPrimeDom_iff]
    exact ⟨uH2, huH2_dom, rfl⟩
  obtain ⟨T, hT, U, ⟨hUmild, hU0, _⟩, _, hUclass⟩ := hS_wp Ψ
  obtain ⟨hUcd, hUdom⟩ := hUclass hΨ_dom_free
  obtain ⟨hUlin_cont, hUlin_0, _, _, hUlin_class⟩ := hS_lin_wp Ψ
  obtain ⟨hUlin_deriv, hUlin_cd⟩ := hUlin_class hΨ_dom_lin
  exact ⟨Ψ, hΨ_ne, ⟨S, hS_gen, hΨ_dom_free, T, hT, U, hUmild, hU0, hUcd, hUdom⟩,
    ⟨S_lin, hS_lin_gen, hΨ_dom_lin, hUlin_cont, hUlin_0, hUlin_deriv, hUlin_cd⟩⟩

private def piLpSwapCLE {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (σ : Equiv.Perm (Fin 3)) : (PiLp 2 fun _ : Fin 3 ↦ α) ≃L[ℝ] (PiLp 2 fun _ : Fin 3 ↦ α) :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦ u (σ j)
      invFun := fun u ↦ WithLp.toLp 2 fun j ↦ u (σ.symm j)
      map_add' := fun _ _ ↦ by ext j : 1; simp
      map_smul' := fun _ _ ↦ by ext j : 1; simp
      left_inv := fun _ ↦ by ext j : 1; simp
      right_inv := fun _ ↦ by ext j : 1; simp
      norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Equiv.sum_comp σ (fun j ↦ ‖u j‖ ^ 2) }

private lemma piLpSwapCLE_apply {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (σ : Equiv.Perm (Fin 3)) (u : PiLp 2 fun _ : Fin 3 ↦ α) (j : Fin 3) :
    piLpSwapCLE σ u j = u (σ j) := rfl

private def energySwapCLE (σ : Equiv.Perm (Fin 3)) :
    TricrystalEnergySpace ≃L[ℝ] TricrystalEnergySpace :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ WithLp.toLp 2 (piLpSwapCLE σ w.ofLp.1, piLpSwapCLE σ w.ofLp.2)
      invFun := fun w ↦ WithLp.toLp 2 (piLpSwapCLE σ.symm w.ofLp.1, piLpSwapCLE σ.symm w.ofLp.2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (map_smul _ _ _) (map_smul _ _ _))
      left_inv := fun _ ↦ WithLp.ofLp_injective 2
        (Prod.ext ((piLpSwapCLE σ).left_inv _) ((piLpSwapCLE σ).left_inv _))
      right_inv := fun _ ↦ WithLp.ofLp_injective 2
        (Prod.ext ((piLpSwapCLE σ).right_inv _) ((piLpSwapCLE σ).right_inv _))
      norm_map' := fun w ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖piLpSwapCLE σ w.ofLp.1‖ ^ 2 + ‖piLpSwapCLE σ w.ofLp.2‖ ^ 2 =
          ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2
        simp_rw [PiLp.norm_sq_eq_of_L2, piLpSwapCLE_apply]
        rw [Equiv.sum_comp σ (fun j ↦ ‖w.ofLp.1 j‖ ^ 2),
          Equiv.sum_comp σ (fun j ↦ ‖w.ofLp.2 j‖ ^ 2)] }

private lemma piLpSwap_deltaPrime {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    (lam : ℝ) (τ : Equiv.Perm (Fin 3)) (u : TricrystalH2)
    (hu : InTricrystalDeltaPrimeDom c lam u) :
    InTricrystalDeltaPrimeDom c lam (piLpSwapCLE τ u) := by
  have hc_const : ∀ j : Fin 3, c j = c 0 := by
    intro j; match j with | 0 => rfl | 1 => exact hc₀₁.symm | 2 => exact (hc₀₁.trans hc₁₂).symm
  have hderiv : ∀ j : Fin 3, c 0 * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
    intro j
    match j with
    | 0 => rfl
    | 1 => calc c 0 * halfLineH2Deriv (u 1) 0 = c 1 * halfLineH2Deriv (u 1) 0 := by rw [hc_const 1]
      _ = c 0 * halfLineH2Deriv (u 0) 0 := hu.1.symm
    | 2 => calc c 0 * halfLineH2Deriv (u 2) 0 = c 2 * halfLineH2Deriv (u 2) 0 := by rw [hc_const 2]
      _ = c 0 * halfLineH2Deriv (u 0) 0 := (hu.1.trans hu.2.1).symm
  have hu' (i j : Fin 3) : c 0 * halfLineH2Deriv (u i) 0 = c 0 * halfLineH2Deriv (u j) 0 :=
    (hderiv i).trans (hderiv j).symm
  refine ⟨?_, ?_, ?_⟩
  · change c 0 * halfLineH2Deriv (u (τ 0)) 0 = c 1 * halfLineH2Deriv (u (τ 1)) 0
    rw [hc_const 1]; exact hu' (τ 0) (τ 1)
  · change c 1 * halfLineH2Deriv (u (τ 1)) 0 = c 2 * halfLineH2Deriv (u (τ 2)) 0
    rw [hc_const 1, hc_const 2]; exact hu' (τ 1) (τ 2)
  · have hsum : ∑ j : Fin 3, c j * halfLineH2Val ((piLpSwapCLE τ u) j) 0 =
        ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        change c j * halfLineH2Val (u (τ j)) 0 = _; rw [hc_const j, hc_const (τ j)]).trans
        (Equiv.sum_comp τ (fun k ↦ c k * halfLineH2Val (u k) 0))
    rw [hsum, hu.2.2]
    change lam * (c 0 * halfLineH2Deriv (u 0) 0) = lam * (c 0 * halfLineH2Deriv (u (τ 0)) 0)
    exact congrArg (lam * ·) (hu' 0 (τ 0))

private lemma piLpSwap_schrodinger_comm {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    (lam : ℝ) {V : Fin 3 → ℝ → ℝ}
    {hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0))}
    {hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C}
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2) (σ : Equiv.Perm (Fin 3))
    (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    (t : ℝ≥0) (w : TricrystalEnergySpace) :
    S t (energySwapCLE σ w) = energySwapCLE σ (S t w) := by
  have hc_const : ∀ j : Fin 3, c j = c 0 := by
    intro j; match j with | 0 => rfl | 1 => exact hc₀₁.symm | 2 => exact (hc₀₁.trans hc₁₂).symm
  have hV_ae : ∀ j : Fin 3, V j =ᵐ[volume.restrict (Ioi 0)] V 0 := by
    intro j
    match j with
    | 0 => exact EventuallyEq.rfl
    | 1 => exact hV₀₁.symm
    | 2 => exact hV₁₂.symm.trans hV₀₁.symm
  have hsw1 (τ : Equiv.Perm (Fin 3)) (u : TricrystalH1) :
      piLpSwapCLE τ (tricrystalH1ToL2CLM u) = tricrystalH1ToL2CLM (piLpSwapCLE τ u) := by
    ext j : 1; simp [piLpSwapCLE_apply, tricrystalH1ToL2CLM_apply]
  have hsw2 (τ : Equiv.Perm (Fin 3)) (u : TricrystalH2) :
      piLpSwapCLE τ (tricrystalH2ToL2CLM u) = tricrystalH2ToL2CLM (piLpSwapCLE τ u) := by
    ext j : 1; simp [piLpSwapCLE_apply, tricrystalH2ToL2CLM_apply]
  have hswH (τ : Equiv.Perm (Fin 3)) (u : TricrystalH2) :
      piLpSwapCLE τ (tricrystalH2ToH1CLM u) = tricrystalH2ToH1CLM (piLpSwapCLE τ u) := by
    ext j : 1; simp [piLpSwapCLE_apply, tricrystalH2ToH1CLM_apply]
  have hsec (τ : Equiv.Perm (Fin 3)) (u : TricrystalH2) :
      tricrystalSecondDerivCLM c (piLpSwapCLE τ u) =
        piLpSwapCLE τ (tricrystalSecondDerivCLM c u) := by
    ext j : 1; simp [piLpSwapCLE_apply, tricrystalSecondDerivCLM_apply, hc_const]
  have hpot (τ : Equiv.Perm (Fin 3)) (y : TricrystalL2) :
      potentialCLM V hVm hVb (piLpSwapCLE τ y) = piLpSwapCLE τ (potentialCLM V hVm hVb y) := by
    ext j : 1; apply Lp.ext
    filter_upwards [ae_hl_iff.mpr (potentialCLM_apply_ae V hVm hVb (piLpSwapCLE τ y) j),
      ae_hl_iff.mpr (potentialCLM_apply_ae V hVm hVb y (τ j)),
      ae_hl_iff.mpr (hV_ae j), ae_hl_iff.mpr (hV_ae (τ j))] with x h1 h2 hv1 hv2
    change ((potentialCLM V hVm hVb (piLpSwapCLE τ y) j : HalfLineL2) : ℝ → ℝ) x =
      ((potentialCLM V hVm hVb y (τ j) : HalfLineL2) : ℝ → ℝ) x
    rw [h1, h2, piLpSwapCLE_apply, hv1, hv2]
  have hschr_eq : tricrystalSchrodingerOp c lam V hVm hVb =
      (potentialCLM V hVm hVb).toLinearMap +ᵥ tricrystalLaplacianExt c lam := by
    refine LinearPMap.ext (by rw [tricrystalSchrodingerOp_domain, LinearPMap.vadd_domain,
      tricrystalLaplacianExt_domain]) fun y hy₁ hy₂ ↦ ?_
    obtain ⟨u, _, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam y).mp
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hy₁)
    have hyT : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianExt c lam).domain :=
      tricrystalLaplacianExt_domain c lam ▸ (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hy₁)
    rw [tricrystalSchrodingerOp_apply hy₁, LinearPMap.vadd_apply,
      show tricrystalLaplacianExt c lam ⟨tricrystalH2ToL2CLM u, hy₂⟩ =
        tricrystalLaplacianExt c lam ⟨tricrystalH2ToL2CLM u, hyT⟩ from
        congrArg _ (Subtype.ext rfl), tricrystalLaplacianExt_apply hyT]; rfl
  let B := potentialCLM V hVm hVb
  have hgenB : S.generator =
      hamiltonianGenerator (B.toLinearMap +ᵥ tricrystalLaplacianExt c lam) :=
    hgen.trans (congrArg hamiltonianGenerator hschr_eq)
  have hswap_eq (τ : Equiv.Perm (Fin 3)) (uH2 : TricrystalH2) (v₁ : TricrystalH1) :
      energySwapCLE τ (WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁)) =
        WithLp.toLp 2 (tricrystalH2ToH1CLM (piLpSwapCLE τ uH2),
          tricrystalH1ToL2CLM (piLpSwapCLE τ v₁)) :=
    WithLp.ofLp_injective 2 (Prod.ext (hswH τ uH2) (hsw1 τ v₁))
  have hdom_fwd : ∀ (τ : Equiv.Perm (Fin 3)) (x : TricrystalEnergySpace),
      x ∈ S.domain → energySwapCLE τ x ∈ S.domain := fun τ x hx ↦ by
    rw [← S.generator_domain, hgenB, mem_hamiltonian_vadd_domain_iff] at hx ⊢
    obtain ⟨uH2, v₁, huH2, rfl⟩ := hx
    exact ⟨piLpSwapCLE τ uH2, piLpSwapCLE τ v₁,
      piLpSwap_deltaPrime hc₀₁ hc₁₂ lam τ uH2 huH2, hswap_eq τ uH2 v₁⟩
  have hdom : ∀ x : TricrystalEnergySpace, energySwapCLE σ x ∈ S.domain ↔ x ∈ S.domain :=
    fun x ↦ ⟨fun hx ↦ by
        have h1 := hdom_fwd σ.symm (energySwapCLE σ x) hx
        rwa [show energySwapCLE σ.symm = (energySwapCLE σ).symm from rfl,
          (energySwapCLE σ).symm_apply_apply] at h1,
      hdom_fwd σ x⟩
  refine S.map_comm_of_generator_comm (energySwapCLE σ) hdom (fun x hx ↦ ?_) t w
  have hxs_dom : energySwapCLE σ x ∈ S.generator.domain := by
    rw [S.generator_domain, hdom, ← S.generator_domain]; exact hx
  have hxB := hgenB ▸ hx; have hxsB := hgenB ▸ hxs_dom
  rw [linearPMap_congr_apply hgenB hxs_dom hxsB, linearPMap_congr_apply hgenB hx hxB]
  obtain ⟨uH2, v₁, huH2, hx_eq⟩ := (mem_hamiltonian_vadd_domain_iff B c lam x).mp hxB
  have hxs_eq : energySwapCLE σ x =
      WithLp.toLp 2 (tricrystalH2ToH1CLM (piLpSwapCLE σ uH2),
        tricrystalH1ToL2CLM (piLpSwapCLE σ v₁)) := by rw [hx_eq, hswap_eq σ uH2 v₁]
  have hxB' := hx_eq ▸ hxB; have hxsB' := hxs_eq ▸ hxsB
  let G := hamiltonianGenerator (B.toLinearMap +ᵥ tricrystalLaplacianExt c lam)
  rw [congrArg G (Subtype.ext hxs_eq : (⟨energySwapCLE σ x, hxsB⟩ : G.domain) = ⟨_, hxsB'⟩),
    congrArg G (Subtype.ext hx_eq : (⟨x, hxB⟩ : G.domain) = ⟨_, hxB'⟩),
    hamiltonian_vadd_apply B c lam (piLpSwap_deltaPrime hc₀₁ hc₁₂ lam σ uH2 huH2)
      (piLpSwapCLE σ v₁) hxsB', hamiltonian_vadd_apply B c lam huH2 v₁ hxB',
    ← hsw2, hpot, hsec]
  apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
  change -(piLpSwapCLE σ (B (tricrystalH2ToL2CLM uH2)) +
      piLpSwapCLE σ (tricrystalSecondDerivCLM c uH2)) =
    piLpSwapCLE σ (-(B (tricrystalH2ToL2CLM uH2) + tricrystalSecondDerivCLM c uH2))
  rw [← map_add, map_neg]

/-- **Permutation-symmetric subspace invariance (`symmetricEnergySubspace`)**: when `c₀ = c₁ = c₂`
and `V₀ = V₁ = V₂` a.e. on `(0, ∞)`, any semigroup `S` generated by `J E` preserves
`R = (C₁ ∩ H¹(Y)) × C₁`. -/
theorem invariant_symmetricEnergySubspace_linearizedSemigroup {c : Fin 3 → ℝ}
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) {V : Fin 3 → ℝ → ℝ}
    {hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0))}
    {hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C}
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2)
    (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    (t : ℝ≥0) (w : TricrystalEnergySpace) (hw : w ∈ symmetricEnergySubspace) :
    S t w ∈ symmetricEnergySubspace := by
  rw [mem_symmetricEnergySubspace_iff, mem_symmetricH1Subspace_iff, mem_symmetricL2Subspace_iff]
    at hw ⊢
  have h1c : ∀ j : Fin 3, w.ofLp.1 j = w.ofLp.1 0 := fun j ↦ by
    match j with | 0 => rfl | 1 => exact hw.1.1.symm | 2 => exact (hw.1.1.trans hw.1.2).symm
  have h2c : ∀ j : Fin 3, w.ofLp.2 j = w.ofLp.2 0 := fun j ↦ by
    match j with | 0 => rfl | 1 => exact hw.2.1.symm | 2 => exact (hw.2.1.trans hw.2.2).symm
  have hswap (σ : Equiv.Perm (Fin 3)) : energySwapCLE σ w = w :=
    WithLp.ofLp_injective 2 (Prod.ext
      (by ext j : 1; change w.ofLp.1 (σ j) = w.ofLp.1 j; rw [h1c (σ j), h1c j])
      (by ext j : 1; change w.ofLp.2 (σ j) = w.ofLp.2 j; rw [h2c (σ j), h2c j]))
  have h01 : energySwapCLE (Equiv.swap 0 1) (S t w) = S t w :=
    (piLpSwap_schrodinger_comm hc₀₁ hc₁₂ lam hV₀₁ hV₁₂ _ S hgen t w).symm.trans (by rw [hswap])
  have h12 : energySwapCLE (Equiv.swap 1 2) (S t w) = S t w :=
    (piLpSwap_schrodinger_comm hc₀₁ hc₁₂ lam hV₀₁ hV₁₂ _ S hgen t w).symm.trans (by rw [hswap])
  have e01_1 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1 0) h01
  have e12_1 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1 1) h12
  have e01_2 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.2 0) h01
  have e12_2 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.2 1) h12
  change (S t w).ofLp.1 (Equiv.swap 0 1 0) = (S t w).ofLp.1 0 at e01_1
  change (S t w).ofLp.1 (Equiv.swap 1 2 1) = (S t w).ofLp.1 1 at e12_1
  change (S t w).ofLp.2 (Equiv.swap 0 1 0) = (S t w).ofLp.2 0 at e01_2
  change (S t w).ofLp.2 (Equiv.swap 1 2 1) = (S t w).ofLp.2 1 at e12_2
  simp only [Equiv.swap_apply_left] at e01_1 e12_1 e01_2 e12_2
  exact ⟨⟨e01_1.symm, e12_1.symm⟩, ⟨e01_2.symm, e12_2.symm⟩⟩

/-- **Free Hamiltonian symmetric invariance**: when `c₀ = c₁ = c₂`, any semigroup generated by
`hamiltonianGenerator (tricrystalLaplacianExt c lam)` preserves `symmetricEnergySubspace`. -/
theorem invariant_symmetricEnergySubspace_freeSemigroup {c : Fin 3 → ℝ}
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ)
    (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam))
    (t : ℝ≥0) (w : TricrystalEnergySpace) (hw : w ∈ symmetricEnergySubspace) :
    S t w ∈ symmetricEnergySubspace := by
  let zeroV : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
  let hVm : ∀ j : Fin 3, AEStronglyMeasurable (zeroV j) (volume.restrict (Ioi 0)) :=
    fun _ ↦ aestronglyMeasurable_const
  let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |zeroV j x| ≤ C :=
    fun _ ↦ ⟨0, Eventually.of_forall fun _ ↦ by simp [zeroV]⟩
  have hpot0 : potentialCLM zeroV hVm hVb = 0 := by
    ext1 y; ext j : 1; apply Lp.ext
    filter_upwards [ae_hl_iff.mpr (potentialCLM_apply_ae zeroV hVm hVb y j),
      Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ))] with x hx hz
    rw [_root_.zero_apply, PiLp.zero_apply, hx, hz]; simp [zeroV]
  have hop : tricrystalSchrodingerOp c lam zeroV hVm hVb = tricrystalLaplacianExt c lam := by
    refine LinearPMap.ext (tricrystalSchrodingerOp_domain c lam zeroV hVm hVb |>.trans
      (tricrystalLaplacianExt_domain c lam).symm) fun y hy₁ hy₂ ↦ ?_
    obtain ⟨u, _, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam y).mp
      (tricrystalLaplacianExt_domain c lam ▸ hy₂)
    rw [tricrystalSchrodingerOp_apply hy₁, tricrystalLaplacianExt_apply hy₂, hpot0,
      _root_.zero_apply, zero_add]
  exact invariant_symmetricEnergySubspace_linearizedSemigroup hc₀₁ hc₁₂ lam
    (EventuallyEq.rfl : zeroV 0 =ᵐ[volume.restrict (Ioi 0)] zeroV 1)
    (EventuallyEq.rfl : zeroV 1 =ᵐ[volume.restrict (Ioi 0)] zeroV 2)
    S (hgen.trans (congrArg hamiltonianGenerator hop.symm)) t w hw

end Papers.arxiv_2104_09911

end
