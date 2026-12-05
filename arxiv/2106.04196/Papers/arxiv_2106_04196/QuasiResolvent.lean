module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.MinimalMaximalOp
public import Papers.arxiv_2106_04196.QuasiResolventKernel

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Semiclassical Analysis in the Limit Circle Case: Quasiresolvent Right-Inverse and Asymptotics

Formalization of Section 3.2–3.3 of D. R. Yafaev, *Semiclassical analysis in the limit circle case*
(`arXiv:2106.04196`), proving Theorem `res` (`(H_max - z I) R(z) = I`), Corollary `res1`
(`u = Γ(z; h) φ_z + R(z) h`), the large-$x$ asymptotic formula (`\label{eq:Ras}`), and entire
analyticity $z \mapsto \mathcal{R}(z) \in \mathcal{B}(L^2(\mathbb{R}_+))$.

## Main declarations

* `Papers.«arxiv-2106.04196».quasiResolvent_mem_maxOp_domain`,
  `Papers.«arxiv-2106.04196».maxOp_sub_smul_quasiResolvent`:
  Theorem `res` (`\label{res}`, `\label{eq:qres}`, `\label{eq:qres1}`).
* `Papers.«arxiv-2106.04196».quasiResolventCoord`,
  `Papers.«arxiv-2106.04196».quasiResolventCoord_unique`,
  `Papers.«arxiv-2106.04196».eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul`:
  Corollary `res1` (`\label{res1}`, `\label{eq:qres3}`).
* `Papers.«arxiv-2106.04196».quasiResolventFn_asymp`:
  large-$x$ asymptotic formula (`\label{eq:Ras}`) for $(\mathcal{R}(z) h)(x)$.
* `Papers.«arxiv-2106.04196».differentiable_quasiResolvent`:
  entire analyticity of $z \mapsto \mathcal{R}(z)$ on $\mathbb{C}$.
-/

namespace Papers.arxiv_2106_04196

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology InnerProductSpace Ring

private lemma isMaxPair_quasiResolvent {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    IsMaxPair p q α (quasiResolvent hcoeff α hl2 z h)
      (z • quasiResolvent hcoeff α hl2 z h + h) := by
  let ũ := quasiResolventFn p q α z h
  let ũ' := quasiResolventFnDeriv p q α z h
  let f : ℝ → ℂ := fun y ↦ -((q y : ℂ) + z) * ũ y - (h : ℝ → ℂ) y
  have hf_int : ∀ b > 0, IntegrableOn f (Set.Icc 0 b) := fun b _ ↦ by
    have hc : ContinuousOn (fun y ↦ -((q y : ℂ) + z) * ũ y) (Set.Icc 0 b) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add continuousOn_const).neg.mul
        (continuousOn_quasiResolventFn hcoeff α hl2 z h)).mono Icc_subset_Ici_self
    have hh_icc : IntegrableOn (h : ℝ → ℂ) (Set.Icc 0 b) := by
      have h1 : IntegrableOn (h : ℝ → ℂ) (Set.Ioc (0 : ℝ) b) :=
        ((Lp.memLp h).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable
          one_le_two
      rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hc.integrableOn_Icc.sub hh_icc
  have hftc_sol : ∀ {u u' : ℝ → ℂ}, SturmLiouville.IsSol p q z u u' →
      ∀ {t : ℝ}, 0 ≤ t →
        (p t : ℂ) * u' t - (p 0 : ℂ) * u' 0 =
          ∫ s in (0 : ℝ)..t, -((q s : ℂ) + z) * u s := by
    intro u u' hsol t ht0
    have hcont1 : ContinuousOn (fun s ↦ (p s : ℂ) * u' s) (Set.Icc 0 t) :=
      ((Complex.continuous_ofReal.comp_continuousOn hcoeff.continuousOn_p).mul
        (hsol.continuousOn_u' hcoeff.continuousOn_p hcoeff.hp_pos)).mono Icc_subset_Ici_self
    have hcont2 : ContinuousOn (fun s ↦ -((q s : ℂ) + z) * u s) (Set.Icc 0 t) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
        continuousOn_const).neg.mul hsol.continuousOn_u).mono Icc_subset_Ici_self
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hcont1
      (fun s hs ↦ ((hsol s (Ioo_subset_Icc_self hs).1).2).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi,
          by change (-1 : ℝ) < s; have hs0 : (0 : ℝ) < s := hs.1; linarith,
          fun r hr ↦ by
            change (0 : ℝ) ≤ r; have hs0 : (0 : ℝ) < s := hs.1
            have hsr : s < r := hr.2; linarith⟩))
      (hcont2.intervalIntegrable_of_Icc ht0)).symm
  refine ⟨ũ, ũ', f, coeFn_quasiResolvent_ae hcoeff α hl2 z h,
    fun x hx ↦ hasDerivWithinAt_quasiResolventFn hcoeff α hl2 z h hx,
    continuousOn_quasiResolventFnDeriv hcoeff α hl2 z h,
    satisfiesBCZero_quasiResolventFn hcoeff α hl2 z h,
    fun b hb ↦ ⟨hf_int b hb, fun x hx ↦ ?_⟩, ?_⟩
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp
    · let φ := SturmLiouville.regPhi p q α z
      let φ' := SturmLiouville.regPhiDeriv p q α z
      let θ := SturmLiouville.regTheta p q α z
      let θ' := SturmLiouville.regThetaDeriv p q α z
      let g_φ : ℝ → ℂ := fun s ↦ -((q s : ℂ) + z) * φ s
      let g_θ : ℝ → ℂ := fun s ↦ -((q s : ℂ) + z) * θ s
      let A : ℝ → ℂ := fun t ↦ ∫ y in Set.Ioo (0 : ℝ) t, φ y * (h : ℝ → ℂ) y
      let B : ℝ → ℂ := fun t ↦ ∫ y in Set.Ioi t, θ y * (h : ℝ → ℂ) y
      have hφ_int := integrableOn_regPhi_mul_Ioi hcoeff α hl2 z h
      have hθ_int := integrableOn_regTheta_mul_Ioi hcoeff α hl2 z h
      have hsub_x : Set.Ioc (0 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := Ioc_subset_Ioi_self
      have hgφ_cont : ContinuousOn g_φ (Set.Icc 0 x) :=
        (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
          continuousOn_const).neg.mul
          (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u).mono Icc_subset_Ici_self
      have hgθ_cont : ContinuousOn g_θ (Set.Icc 0 x) :=
        (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
          continuousOn_const).neg.mul
          (SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u).mono Icc_subset_Ici_self
      have hgφ_ioc : IntegrableOn g_φ (Set.Ioc 0 x) :=
        hgφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hgθ_ioc : IntegrableOn g_θ (Set.Ioc 0 x) :=
        hgθ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hB0 : B 0 = (∫ y in Set.Ioc (0 : ℝ) x, θ y * (h : ℝ → ℂ) y) + B x := by
        simp only [B]
        rw [← Set.Ioc_union_Ioi_eq_Ioi hx_pos.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
          measurableSet_Ioi (hθ_int.mono_set hsub_x)
          (hθ_int.mono_set (Set.Ioi_subset_Ioi hx_pos.le))]
      have h_split_lhs : (p x : ℂ) * ũ' x - (p 0 : ℂ) * ũ' 0 =
          ((p x : ℂ) * θ' x - (p 0 : ℂ) * θ' 0) * A x +
          ((p x : ℂ) * φ' x - (p 0 : ℂ) * φ' 0) * B x +
          ∫ y in Set.Ioc (0 : ℝ) x,
            (p 0 : ℂ) * (θ' 0 * φ y - φ' 0 * θ y) * (h : ℝ → ℂ) y := by
        have hA0 : A 0 = 0 := by simp [A]
        have hlin : (∫ y in Set.Ioc (0 : ℝ) x,
            (p 0 : ℂ) * (θ' 0 * φ y - φ' 0 * θ y) * (h : ℝ → ℂ) y) =
            (p 0 : ℂ) * θ' 0 * A x -
              (p 0 : ℂ) * φ' 0 * ∫ y in Set.Ioc (0 : ℝ) x, θ y * (h : ℝ → ℂ) y := by
          have hfun : (fun y ↦ (p 0 : ℂ) * (θ' 0 * φ y - φ' 0 * θ y) * (h : ℝ → ℂ) y) =
              fun y ↦ ((p 0 : ℂ) * θ' 0) * (φ y * (h : ℝ → ℂ) y) -
                ((p 0 : ℂ) * φ' 0) * (θ y * (h : ℝ → ℂ) y) := by ext y; ring
          rw [hfun, integral_sub ((hφ_int.mono_set hsub_x).const_mul _)
            ((hθ_int.mono_set hsub_x).const_mul _), integral_const_mul, integral_const_mul,
            show (∫ y in Set.Ioc (0 : ℝ) x, φ y * (h : ℝ → ℂ) y) = A x from
              integral_Ioc_eq_integral_Ioo]
        rw [hlin]
        simp only [ũ', quasiResolventFnDeriv_apply, φ, φ', θ, θ', A, B] at hA0 hB0 ⊢
        rw [hA0, hB0]; ring
      let μx : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) x)
      let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
      have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
      have h_fub : ∀ (g : ℝ → ℂ) (k : ℝ → ℂ),
          IntegrableOn g (Set.Ioc 0 x) → IntegrableOn k (Set.Ioc 0 x) →
          (∫ y in Set.Ioc (0 : ℝ) x, (∫ s in (0 : ℝ)..y, g s) * k y) =
            ∫ s in Set.Ioc (0 : ℝ) x, g s * (∫ y in Set.Icc s x, k y) := by
        intro g k hg hk
        have hswap := MeasureTheory.integral_integral_swap
          (f := fun y s ↦ S.indicator (fun q : ℝ × ℝ ↦ k q.1 * g q.2) (y, s))
          ((hk.mul_prod hg).indicator (μ := μx.prod μx) hS_meas)
        have hl : (∫ y in Set.Ioc (0 : ℝ) x,
            ∫ s in Set.Ioc (0 : ℝ) x, S.indicator (fun q : ℝ × ℝ ↦ k q.1 * g q.2) (y, s)) =
            ∫ y in Set.Ioc (0 : ℝ) x, (∫ s in (0 : ℝ)..y, g s) * k y := by
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
          have hsl : (∫ s in Set.Ioc (0 : ℝ) x,
              S.indicator (fun q : ℝ × ℝ ↦ k q.1 * g q.2) (y, s)) =
              ∫ s in Set.Ioc (0 : ℝ) x, (Set.Ioc (0 : ℝ) y).indicator (fun s ↦ k y * g s) s := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
            by_cases hsy : s ≤ y <;> simp [hsy, hs.1]
          rw [hsl, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hy.2),
            integral_const_mul, ← intervalIntegral.integral_of_le hy.1.le, mul_comm]
        have hr : (∫ s in Set.Ioc (0 : ℝ) x,
            ∫ y in Set.Ioc (0 : ℝ) x, S.indicator (fun q : ℝ × ℝ ↦ k q.1 * g q.2) (y, s)) =
            ∫ s in Set.Ioc (0 : ℝ) x, g s * (∫ y in Set.Icc s x, k y) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hsl : (∫ y in Set.Ioc (0 : ℝ) x,
              S.indicator (fun q : ℝ × ℝ ↦ k q.1 * g q.2) (y, s)) =
              ∫ y in Set.Ioc (0 : ℝ) x, (Set.Icc s x).indicator (fun y ↦ k y * g s) y := by
            refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
            simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc]
            by_cases hsy : s ≤ y <;> simp [hsy, hy.2]
          rw [hsl, integral_indicator measurableSet_Icc,
            Measure.restrict_restrict_of_subset (Icc_subset_Ioc_left hs.1), integral_mul_const,
            mul_comm]
        rw [← hl, hswap, hr]
      have h_ker_int : (∫ y in Set.Ioc (0 : ℝ) x,
          (p 0 : ℂ) * (θ' 0 * φ y - φ' 0 * θ y) * (h : ℝ → ℂ) y) =
          (∫ y in Set.Ioc (0 : ℝ) x, -(h : ℝ → ℂ) y) -
          (∫ y in Set.Ioc (0 : ℝ) x, (∫ s in (0 : ℝ)..y, g_θ s) * (φ y * (h : ℝ → ℂ) y)) +
          (∫ y in Set.Ioc (0 : ℝ) x, (∫ s in (0 : ℝ)..y, g_φ s) * (θ y * (h : ℝ → ℂ) y)) := by
        have hpt : ∀ y ∈ Set.Ioc (0 : ℝ) x,
            (p 0 : ℂ) * (θ' 0 * φ y - φ' 0 * θ y) * (h : ℝ → ℂ) y =
            -(h : ℝ → ℂ) y - (∫ s in (0 : ℝ)..y, g_θ s) * (φ y * (h : ℝ → ℂ) y) +
              (∫ s in (0 : ℝ)..y, g_φ s) * (θ y * (h : ℝ → ℂ) y) := by
          intro y hy
          have hW := SturmLiouville.wronskian_regPhi_regTheta hcoeff α z hy.1.le
          simp only [SturmLiouville.wronskian_apply] at hW
          have h1 := hftc_sol (SturmLiouville.isSol_regTheta hcoeff α z) hy.1.le
          have h2 := hftc_sol (SturmLiouville.isSol_regPhi hcoeff α z) hy.1.le
          change (p y : ℂ) * θ' y - (p 0 : ℂ) * θ' 0 = ∫ s in (0 : ℝ)..y, g_θ s at h1
          change (p y : ℂ) * φ' y - (p 0 : ℂ) * φ' 0 = ∫ s in (0 : ℝ)..y, g_φ s at h2
          rw [← h1, ← h2]
          have halg : (p 0 : ℂ) * (θ' 0 * φ y - φ' 0 * θ y) * (h : ℝ → ℂ) y =
              -((p y : ℂ) * (φ' y * θ y - φ y * θ' y)) * (h : ℝ → ℂ) y -
                ((p y : ℂ) * θ' y - (p 0 : ℂ) * θ' 0) * (φ y * (h : ℝ → ℂ) y) +
                ((p y : ℂ) * φ' y - (p 0 : ℂ) * φ' 0) * (θ y * (h : ℝ → ℂ) y) := by ring
          rw [halg, hW]; ring
        have hint_1 : IntegrableOn (fun y ↦ -(h : ℝ → ℂ) y) (Set.Ioc 0 x) :=
          (((Lp.memLp h).mono_measure (Measure.restrict_mono hsub_x le_rfl)).integrable
            one_le_two).neg
        have hint_2 : IntegrableOn
            (fun y ↦ (∫ s in (0 : ℝ)..y, g_θ s) * (φ y * (h : ℝ → ℂ) y)) (Set.Ioc 0 x) := by
          have hc : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..y, g_θ s) (Set.Icc 0 x) :=
            continuousOn_intervalIntegral_Icc hgθ_cont.integrableOn_Icc
          exact ((hφ_int.mono_set hsub_x).mul_continuousOn_of_subset hc measurableSet_Ioc
            isCompact_Icc Ioc_subset_Icc_self).congr_fun
            (fun y _ ↦ mul_comm _ _) measurableSet_Ioc
        have hint_3 : IntegrableOn
            (fun y ↦ (∫ s in (0 : ℝ)..y, g_φ s) * (θ y * (h : ℝ → ℂ) y)) (Set.Ioc 0 x) := by
          have hc : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..y, g_φ s) (Set.Icc 0 x) :=
            continuousOn_intervalIntegral_Icc hgφ_cont.integrableOn_Icc
          exact ((hθ_int.mono_set hsub_x).mul_continuousOn_of_subset hc measurableSet_Ioc
            isCompact_Icc Ioc_subset_Icc_self).congr_fun
            (fun y _ ↦ mul_comm _ _) measurableSet_Ioc
        have hint_12 : IntegrableOn
            (fun y ↦ -(h : ℝ → ℂ) y - (∫ s in (0 : ℝ)..y, g_θ s) * (φ y * (h : ℝ → ℂ) y))
            (Set.Ioc 0 x) := hint_1.sub hint_2
        rw [setIntegral_congr_fun measurableSet_Ioc hpt,
          integral_add (f := fun y ↦ -(h : ℝ → ℂ) y -
            (∫ s in (0 : ℝ)..y, g_θ s) * (φ y * (h : ℝ → ℂ) y))
            (g := fun y ↦ (∫ s in (0 : ℝ)..y, g_φ s) * (θ y * (h : ℝ → ℂ) y)) hint_12 hint_3,
          integral_sub (f := fun y ↦ -(h : ℝ → ℂ) y)
            (g := fun y ↦ (∫ s in (0 : ℝ)..y, g_θ s) * (φ y * (h : ℝ → ℂ) y)) hint_1 hint_2]
      rw [h_split_lhs, h_ker_int,
        h_fub g_θ (fun y ↦ φ y * (h : ℝ → ℂ) y) hgθ_ioc (hφ_int.mono_set hsub_x),
        h_fub g_φ (fun y ↦ θ y * (h : ℝ → ℂ) y) hgφ_ioc (hθ_int.mono_set hsub_x),
        hftc_sol (SturmLiouville.isSol_regTheta hcoeff α z) hx_pos.le,
        hftc_sol (SturmLiouville.isSol_regPhi hcoeff α z) hx_pos.le,
        intervalIntegral.integral_of_le hx_pos.le, intervalIntegral.integral_of_le hx_pos.le,
        ← integral_mul_const, ← integral_mul_const]
      have h_comb : (∫ s in Set.Ioc (0 : ℝ) x, g_θ s * A x) +
          (∫ s in Set.Ioc (0 : ℝ) x, g_φ s * B x) +
          ((∫ y in Set.Ioc (0 : ℝ) x, -(h : ℝ → ℂ) y) -
            (∫ s in Set.Ioc (0 : ℝ) x, g_θ s * ∫ y in Set.Icc s x, φ y * (h : ℝ → ℂ) y) +
            (∫ s in Set.Ioc (0 : ℝ) x, g_φ s * ∫ y in Set.Icc s x, θ y * (h : ℝ → ℂ) y)) =
          ∫ y in (0 : ℝ)..x, f y := by
        have hint_a : IntegrableOn (fun s ↦ g_θ s * A x) (Set.Ioc 0 x) := hgθ_ioc.mul_const _
        have hint_b : IntegrableOn (fun s ↦ g_φ s * B x) (Set.Ioc 0 x) := hgφ_ioc.mul_const _
        have hint_c : IntegrableOn (fun y ↦ -(h : ℝ → ℂ) y) (Set.Ioc 0 x) :=
          (((Lp.memLp h).mono_measure (Measure.restrict_mono hsub_x le_rfl)).integrable
            one_le_two).neg
        have hint_d : (∫ s in Set.Ioc (0 : ℝ) x, g_θ s * ∫ y in Set.Icc s x, φ y * (h : ℝ → ℂ) y) =
            ∫ s in Set.Ioc (0 : ℝ) x, g_θ s * (A x - A s) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          congr 1
          rw [integral_Icc_eq_integral_Ioc]
          simp only [A, ← integral_Ioc_eq_integral_Ioo]
          rw [← Set.Ioc_union_Ioc_eq_Ioc hs.1.le hs.2, setIntegral_union
            (Set.disjoint_left.mpr fun (y : ℝ) (h1 : y ∈ Set.Ioc (0 : ℝ) s)
              (h2 : y ∈ Set.Ioc s x) ↦ not_lt.mpr h1.2 h2.1)
            measurableSet_Ioc (hφ_int.mono_set (Ioc_subset_Ioc_right hs.2 |>.trans hsub_x))
            (hφ_int.mono_set ((Set.Ioc_subset_Ioc_left hs.1.le).trans hsub_x))]
          ring
        have hint_e : (∫ s in Set.Ioc (0 : ℝ) x, g_φ s * ∫ y in Set.Icc s x, θ y * (h : ℝ → ℂ) y) =
            ∫ s in Set.Ioc (0 : ℝ) x, g_φ s * (B s - B x) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          congr 1
          rw [integral_Icc_eq_integral_Ioc]
          simp only [B]
          rw [← Set.Ioc_union_Ioi_eq_Ioi hs.2, setIntegral_union Set.Ioc_disjoint_Ioi_same
            measurableSet_Ioi
            (hθ_int.mono_set ((Set.Ioc_subset_Ioc_left hs.1.le).trans hsub_x))
            (hθ_int.mono_set (Set.Ioi_subset_Ioi (hs.1.le.trans hs.2)))]
          ring
        have hA_cont : ContinuousOn A (Set.Icc 0 x) := by
          have h1 : ContinuousOn (fun s ↦ ∫ y in (0 : ℝ)..s,
              (Set.Ioi (0 : ℝ)).indicator (fun y ↦ φ y * (h : ℝ → ℂ) y) y) (Set.Icc 0 x) :=
            (intervalIntegral.continuous_primitive
              (fun u v ↦ (hφ_int.integrable_indicator measurableSet_Ioi).intervalIntegrable)
              0).continuousOn
          refine h1.congr fun s hs ↦ ?_
          dsimp only
          have hI : (∫ y in (0 : ℝ)..s,
              (Set.Ioi (0 : ℝ)).indicator (fun y ↦ φ y * (h : ℝ → ℂ) y) y) = A s := by
            rw [intervalIntegral.integral_of_le hs.1, setIntegral_indicator measurableSet_Ioi,
              Set.inter_eq_left.mpr Ioc_subset_Ioi_self]
            simp [A, ← integral_Ioc_eq_integral_Ioo]
          exact hI.symm
        have hB_cont : ContinuousOn B (Set.Icc 0 x) := by
          have h1 : ContinuousOn (fun s ↦ (∫ y in Set.Ioi (0 : ℝ), θ y * (h : ℝ → ℂ) y) -
              ∫ y in (0 : ℝ)..s, (Set.Ioi (0 : ℝ)).indicator (fun y ↦ θ y * (h : ℝ → ℂ) y) y)
              (Set.Icc 0 x) :=
            continuousOn_const.sub (intervalIntegral.continuous_primitive
              (fun u v ↦ (hθ_int.integrable_indicator measurableSet_Ioi).intervalIntegrable)
              0).continuousOn
          refine h1.congr fun s hs ↦ ?_
          dsimp only
          have hI : (∫ y in Set.Ioi (0 : ℝ), θ y * (h : ℝ → ℂ) y) -
              (∫ y in (0 : ℝ)..s, (Set.Ioi (0 : ℝ)).indicator (fun y ↦ θ y * (h : ℝ → ℂ) y) y) =
              B s := by
            rw [intervalIntegral.integral_of_le hs.1, setIntegral_indicator measurableSet_Ioi,
              Set.inter_eq_left.mpr Ioc_subset_Ioi_self, ← Set.Ioc_union_Ioi_eq_Ioi hs.1,
              setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
                (hθ_int.mono_set Ioc_subset_Ioi_self)
                (hθ_int.mono_set (Set.Ioi_subset_Ioi hs.1)), add_sub_cancel_left]
          exact hI.symm
        have hint_d' : IntegrableOn (fun s ↦ g_θ s * (A x - A s)) (Set.Ioc 0 x) :=
          hgθ_ioc.mul_continuousOn_of_subset (continuousOn_const.sub hA_cont) measurableSet_Ioc
            isCompact_Icc Ioc_subset_Icc_self
        have hint_e' : IntegrableOn (fun s ↦ g_φ s * (B s - B x)) (Set.Ioc 0 x) :=
          hgφ_ioc.mul_continuousOn_of_subset (hB_cont.sub continuousOn_const) measurableSet_Ioc
            isCompact_Icc Ioc_subset_Icc_self
        have hint_ab := hint_a.add hint_b
        have hint_cd := hint_c.sub hint_d'
        have hint_cde := hint_cd.add hint_e'
        rw [hint_d, hint_e, intervalIntegral.integral_of_le hx_pos.le,
          ← integral_add (f := fun s ↦ g_θ s * A x) (g := fun s ↦ g_φ s * B x) hint_a hint_b,
          ← integral_sub (f := fun s ↦ -(h : ℝ → ℂ) s) (g := fun s ↦ g_θ s * (A x - A s))
            hint_c hint_d',
          ← integral_add (f := fun s ↦ -(h : ℝ → ℂ) s - g_θ s * (A x - A s))
            (g := fun s ↦ g_φ s * (B s - B x)) hint_cd hint_e',
          ← integral_add (f := fun s ↦ g_θ s * A x + g_φ s * B x)
            (g := fun s ↦ -(h : ℝ → ℂ) s - g_θ s * (A x - A s) + g_φ s * (B s - B x))
            hint_ab hint_cde]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        simp only [f, ũ, quasiResolventFn_apply, g_θ, g_φ, φ, θ, A, B]; ring
      exact h_comb
  · filter_upwards [Lp.coeFn_add (z • quasiResolvent hcoeff α hl2 z h) h,
      Lp.coeFn_smul z (quasiResolvent hcoeff α hl2 z h),
      coeFn_quasiResolvent_ae hcoeff α hl2 z h] with x hadd hsmul hq
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hq, smul_eq_mul]
    simp only [f, ũ]; ring

/-- Theorem `res` (`\label{res}`, `\label{eq:qres}`): for every $z \in \mathbb{C}$, the
quasiresolvent maps $L^2(\mathbb{R}_+)$ into $\mathcal{D}(H_{\max})$. -/
theorem quasiResolvent_mem_maxOp_domain {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    quasiResolvent hcoeff α hl2 z h ∈ (maxOp p q α).domain := by
  obtain ⟨y, hy1, _⟩ := (maxOp p q α).mem_graph_iff.mp
    ((mem_maxOp_graph_iff p q α _ _).mpr (isMaxPair_quasiResolvent hcoeff α hl2 z h))
  dsimp only at hy1
  rw [← hy1]
  exact y.property

/-- Theorem `res` (`\label{res}`, `\label{eq:qres1}`): for every $z \in \mathbb{C}$,
$(H_{\max} - z I)\mathcal{R}(z) = I$ on $L^2(\mathbb{R}_+)$. -/
theorem maxOp_sub_smul_quasiResolvent {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    (maxOp p q α)
        ⟨quasiResolvent hcoeff α hl2 z h,
          quasiResolvent_mem_maxOp_domain hcoeff α hl2 z h⟩ -
      z • quasiResolvent hcoeff α hl2 z h = h := by
  obtain ⟨y, hy1, hy2⟩ := (maxOp p q α).mem_graph_iff.mp
    ((mem_maxOp_graph_iff p q α _ _).mpr (isMaxPair_quasiResolvent hcoeff α hl2 z h))
  have hy_eq : y = ⟨quasiResolvent hcoeff α hl2 z h,
      quasiResolvent_mem_maxOp_domain hcoeff α hl2 z h⟩ := Subtype.ext hy1
  dsimp only at hy2
  rw [← hy_eq, hy2, add_sub_cancel_left]

/-! ### 3.3 Solution Decomposition and Large-$x$ Asymptotics -/

/-- The unique scalar coordinate $\Gamma(z; h) \in \mathbb{C}$ in Corollary `res1`
(`\label{res1}`, `\label{eq:qres3}`) such that $u = \Gamma(z; h)\varphi_z + \mathcal{R}(z) h$. -/
def quasiResolventCoord {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ)
    (u h : L2HalfLine) : ℂ :=
  ⟪regPhiL2 hcoeff α hl2 z, u - quasiResolvent hcoeff α hl2 z h⟫_ℂ /
    ⟪regPhiL2 hcoeff α hl2 z, regPhiL2 hcoeff α hl2 z⟫_ℂ

theorem quasiResolventCoord_def {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ)
    (u h : L2HalfLine) :
    quasiResolventCoord hcoeff α hl2 z u h =
      ⟪regPhiL2 hcoeff α hl2 z, u - quasiResolvent hcoeff α hl2 z h⟫_ℂ /
        ⟪regPhiL2 hcoeff α hl2 z, regPhiL2 hcoeff α hl2 z⟫_ℂ := by
  rw [quasiResolventCoord]

private lemma regPhiL2_ne_zero {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    regPhiL2 hcoeff α hl2 z ≠ 0 := by
  intro h0
  have hae : SturmLiouville.regPhi p q α z =ᵐ[halfLineMeasure] (0 : ℝ → ℂ) :=
    (coeFn_regPhiL2_ae hcoeff α hl2 z).symm.trans
      (by rw [h0]; exact Lp.coeFn_zero ℂ 2 halfLineMeasure)
  have heq0 := eqOn_Ici_zero_of_ae_eq_halfLine
    (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u continuousOn_const hae self_mem_Ici
  cases α with
  | finite a =>
    rw [SturmLiouville.regPhi_finite_zero hcoeff a z] at heq0
    exact one_ne_zero heq0
  | dirichlet =>
    have hsol0 := SturmLiouville.isSol_regPhi hcoeff .dirichlet z
    have hae_i : Set.EqOn (SturmLiouville.regPhi p q .dirichlet z) (0 : ℝ → ℂ) (Set.Ici 0) :=
      eqOn_Ici_zero_of_ae_eq_halfLine hsol0.continuousOn_u continuousOn_const hae
    have hd_zero : derivWithin (SturmLiouville.regPhi p q .dirichlet z) (Set.Ici 0) 0 = 0 := by
      have hc : derivWithin (SturmLiouville.regPhi p q .dirichlet z) (Set.Ici 0) 0 =
          derivWithin (Function.const ℝ (0 : ℂ)) (Set.Ici 0) 0 :=
        derivWithin_congr hae_i heq0
      rw [hc, derivWithin_const]; rfl
    have hd_one : derivWithin (SturmLiouville.regPhi p q .dirichlet z) (Set.Ici 0) 0 = 1 := by
      rw [← SturmLiouville.regPhiDeriv_dirichlet_zero hcoeff z]
      exact (hsol0 0 self_mem_Ici).1.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    exact zero_ne_one (hd_zero.symm.trans hd_one)

/-- Uniqueness of the scalar coordinate $\Gamma(z; h)$ in `u = Γ • φ_z + R(z) h`. -/
theorem quasiResolventCoord_unique {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) {u h : L2HalfLine} {Γ : ℂ}
    (hu : u = Γ • regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z h) :
    Γ = quasiResolventCoord hcoeff α hl2 z u h := by
  have hsub : u - quasiResolvent hcoeff α hl2 z h = Γ • regPhiL2 hcoeff α hl2 z :=
    sub_eq_of_eq_add hu
  have hne : ⟪regPhiL2 hcoeff α hl2 z, regPhiL2 hcoeff α hl2 z⟫_ℂ ≠ 0 :=
    inner_self_ne_zero.mpr (regPhiL2_ne_zero hcoeff α hl2 z)
  simp only [quasiResolventCoord, hsub, inner_smul_right, mul_div_cancel_right₀ _ hne]

/-- Corollary `res1` (`\label{res1}`, `\label{eq:qres3}`): every solution
$u \in \mathcal{D}(H_{\max})$ of $(H_{\max} - z I) u = h$ decomposes as
$u = \Gamma(z; h)\varphi_z + \mathcal{R}(z) h$. -/
theorem eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) {u : L2HalfLine}
    (hu : u ∈ (maxOp p q α).domain) {h : L2HalfLine}
    (heq : (maxOp p q α) ⟨u, hu⟩ - z • u = h) :
    u = quasiResolventCoord hcoeff α hl2 z u h • regPhiL2 hcoeff α hl2 z +
      quasiResolvent hcoeff α hl2 z h := by
  let v := u - quasiResolvent hcoeff α hl2 z h
  have hu_gr : (u, z • u + h) ∈ (maxOp p q α).graph :=
    (maxOp p q α).mem_graph_iff.mpr ⟨⟨u, hu⟩, rfl, by
      dsimp only; rw [← heq, add_comm, sub_add_cancel]⟩
  have hr_gr : (quasiResolvent hcoeff α hl2 z h, z • quasiResolvent hcoeff α hl2 z h + h) ∈
      (maxOp p q α).graph :=
    (mem_maxOp_graph_iff p q α _ _).mpr (isMaxPair_quasiResolvent hcoeff α hl2 z h)
  have hv_gr : (v, z • v) ∈ (maxOp p q α).graph := by
    have hsub := (maxOp p q α).graph.sub_mem hu_gr hr_gr
    have hpair_eq : (u, z • u + h) -
        (quasiResolvent hcoeff α hl2 z h, z • quasiResolvent hcoeff α hl2 z h + h) =
        (v, z • v) := by
      rw [Prod.mk_sub_mk]
      exact Prod.ext rfl (by simp only [v, smul_sub]; exact add_sub_add_right_eq_sub _ _ _)
    rwa [hpair_eq] at hsub
  obtain ⟨v₁, v₁', f, hv_ae, hv₁_deriv, hv₁'_cont, hbc, hf_int, hw_ae⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp hv_gr
  have hv₁_cont : ContinuousOn v₁ (Set.Ici (0 : ℝ)) :=
    fun x hx ↦ (hv₁_deriv x hx).continuousWithinAt
  have hf_ae : f =ᵐ[halfLineMeasure] fun x ↦ -((q x : ℂ) + z) * v₁ x := by
    filter_upwards [hw_ae, Lp.coeFn_smul z v, hv_ae] with x hwx hsmul hvx
    change ((z • v : L2HalfLine) : ℝ → ℂ) x = _ at hwx
    rw [hsmul, Pi.smul_apply, hvx, smul_eq_mul] at hwx
    linear_combination hwx
  have hsol_v : SturmLiouville.IsSol p q z v₁ v₁' := by
    intro x hx
    refine ⟨hv₁_deriv x hx, ?_⟩
    let b := x + 1
    have hb : 0 < b := by linarith [show (0 : ℝ) ≤ x from hx]
    obtain ⟨hf_b, hf_ftc⟩ := hf_int b hb
    let g : ℝ → ℂ := fun y ↦ -((q y : ℂ) + z) * v₁ y
    let g_ext : ℝ → ℂ := fun y ↦ g (min (max y 0) b)
    have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
      (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add continuousOn_const).neg.mul
        hv₁_cont).mono Icc_subset_Ici_self
    have hg_ext_eq : Set.EqOn g_ext g (Set.Icc 0 b) := fun y hy ↦ by
      simp only [g_ext, max_eq_left hy.1, min_eq_left hy.2]
    have hg_ext_cont : Continuous g_ext :=
      hg_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun y ↦ ⟨le_min (le_max_right y 0) hb.le, min_le_right _ _⟩
    have hftc_g : ∀ t ∈ Set.Icc (0 : ℝ) b,
        (p t : ℂ) * v₁' t - (p 0 : ℂ) * v₁' 0 = ∫ y in (0 : ℝ)..t, g_ext y := by
      intro t ht
      rw [hf_ftc t ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      have hae1 : f =ᵐ[volume.restrict (Set.Ioc 0 t)] g :=
        ae_restrict_of_ae_restrict_of_subset
          ((Set.Ioc_subset_Ioc_right ht.2).trans Ioc_subset_Ioi_self) hf_ae
      have hae2 : g =ᵐ[volume.restrict (Set.Ioc 0 t)] g_ext :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
          (hg_ext_eq ⟨hy.1.le, hy.2.trans ht.2⟩).symm
      exact integral_congr_ae (hae1.trans hae2)
    have hprim : HasDerivAt (fun t ↦ (p 0 : ℂ) * v₁' 0 + ∫ y in (0 : ℝ)..t, g_ext y)
        (g x) x := by
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hg_ext_cont.intervalIntegrable 0 x)
        hg_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hg_ext_cont.continuousAt
      have heq : g_ext x = g x := hg_ext_eq ⟨hx, by linarith⟩
      rw [heq] at hd
      exact hd.const_add ((p 0 : ℂ) * v₁' 0)
    refine hprim.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    have hmem : Set.Icc (0 : ℝ) b ∈ 𝓝[Set.Ici (0 : ℝ)] x :=
      mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, by change x < b; linarith,
        fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
    filter_upwards [hmem] with t ht
    rw [← hftc_g t ht]; ring
  obtain ⟨Γ, hΓ, _⟩ := SturmLiouville.eq_smul_regPhi_of_isSol_of_satisfiesBCZero hcoeff hsol_v hbc
  have hv_eq : v = Γ • regPhiL2 hcoeff α hl2 z := by
    ext1
    filter_upwards [hv_ae, Lp.coeFn_smul Γ (regPhiL2 hcoeff α hl2 z),
      coeFn_regPhiL2_ae hcoeff α hl2 z, ae_restrict_mem measurableSet_Ioi] with x hvx hsmul hφx hx
    rw [hvx, hsmul, Pi.smul_apply, hφx, smul_eq_mul, hΓ (Ioi_subset_Ici_self hx)]
  have hu_eq : u = Γ • regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z h :=
    eq_add_of_sub_eq hv_eq
  rw [← quasiResolventCoord_unique hcoeff α hl2 z hu_eq]
  exact hu_eq

/-- Large-$x$ asymptotic formula (`\label{eq:Ras}`) for the quasiresolvent:
$$(\mathcal{R}(z) h)(x) = \theta_z(x)\langle h, \varphi_{\bar{z}} \rangle
  + o(|\varphi_z(x)| + |\theta_z(x)|) \quad \text{as } x \to \infty.$$ -/
theorem quasiResolventFn_asymp {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    (fun x ↦ quasiResolventFn p q α z h x -
      SturmLiouville.regTheta p q α z x *
        ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ)
      =o[atTop]
    (fun x ↦ ‖SturmLiouville.regPhi p q α z x‖ + ‖SturmLiouville.regTheta p q α z x‖) := by
  have hφ_int := integrableOn_regPhi_mul_Ioi hcoeff α hl2 z h
  have hθ_int := integrableOn_regTheta_mul_Ioi hcoeff α hl2 z h
  have hinner : (∫ y in Set.Ioi (0 : ℝ), SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) =
      ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ := by
    rw [inner_L2HalfLine_eq_integral]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      (coeFn_regPhiL2_ae hcoeff α hl2 (starRingEnd ℂ z))] with y hy hy0
    rw [hy hy0, ← SturmLiouville.regPhi_conj hcoeff α z (Ioi_subset_Ici_self hy0),
      starRingEnd_self_apply]
  have htend_tail : ∀ {g : ℝ → ℂ}, IntegrableOn g (Set.Ioi (0 : ℝ)) →
      Tendsto (fun x ↦ ‖∫ y in Set.Ioi x, g y‖) atTop (𝓝 0) := by
    intro g hg
    have h1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hg tendsto_id
    have h2 : Tendsto (fun x ↦ (∫ y in Set.Ioi (0 : ℝ), g y) - ∫ y in (0 : ℝ)..x, g y)
        atTop (𝓝 0) := by
      have hs : Tendsto (fun x ↦ (∫ y in Set.Ioi (0 : ℝ), g y) - ∫ y in (0 : ℝ)..x, g y)
          atTop (𝓝 ((∫ y in Set.Ioi (0 : ℝ), g y) - ∫ y in Set.Ioi (0 : ℝ), g y)) :=
        tendsto_const_nhds.sub h1
      rwa [sub_self] at hs
    have h2n : Tendsto (fun x ↦ ‖(∫ y in Set.Ioi (0 : ℝ), g y) - ∫ y in (0 : ℝ)..x, g y‖)
        atTop (𝓝 0) := by
      simpa using h2.norm
    refine h2n.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
    congr 1
    rw [intervalIntegral.integral_of_le hx0, ← Set.Ioc_union_Ioi_eq_Ioi hx0,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Set.Ioi_subset_Ioi hx0)),
      add_sub_cancel_left]
  rw [isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun x ↦
      max ‖∫ y in Set.Ioi x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y‖
        ‖∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y‖)
      atTop (𝓝 0) := by
    simpa using (htend_tail hφ_int).max (htend_tail hθ_int)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hc)] with x hx0 hx_lt
  have hsplit : quasiResolventFn p q α z h x -
      SturmLiouville.regTheta p q α z x *
        ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ =
      -SturmLiouville.regTheta p q α z x *
        (∫ y in Set.Ioi x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
      SturmLiouville.regPhi p q α z x *
        (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) := by
    rw [← hinner]
    have hunion : (∫ y in Set.Ioi (0 : ℝ), SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) =
        (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
        (∫ y in Set.Ioi x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioi_eq_Ioi hx0,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hφ_int.mono_set Ioc_subset_Ioi_self) (hφ_int.mono_set (Set.Ioi_subset_Ioi hx0))]
    simp only [quasiResolventFn_apply]; rw [hunion]; ring
  let M := max ‖∫ y in Set.Ioi x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y‖
    ‖∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y‖
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hnorm_sum : ‖‖SturmLiouville.regPhi p q α z x‖ + ‖SturmLiouville.regTheta p q α z x‖‖ =
      ‖SturmLiouville.regPhi p q α z x‖ + ‖SturmLiouville.regTheta p q α z x‖ :=
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hsplit, hnorm_sum]
  calc ‖-SturmLiouville.regTheta p q α z x *
          (∫ y in Set.Ioi x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
        SturmLiouville.regPhi p q α z x *
          (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y)‖
      ≤ ‖SturmLiouville.regTheta p q α z x‖ *
          ‖∫ y in Set.Ioi x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y‖ +
        ‖SturmLiouville.regPhi p q α z x‖ *
          ‖∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_neg]
        · rw [norm_mul]
    _ ≤ ‖SturmLiouville.regTheta p q α z x‖ * M + ‖SturmLiouville.regPhi p q α z x‖ * M :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    _ = M * (‖SturmLiouville.regPhi p q α z x‖ + ‖SturmLiouville.regTheta p q α z x‖) := by ring
    _ ≤ c * (‖SturmLiouville.regPhi p q α z x‖ + ‖SturmLiouville.regTheta p q α z x‖) :=
        mul_le_mul_of_nonneg_right hx_lt.le (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Realization of the quasiresolvent image $\mathcal{R}(z) h \in L^2(\mathbb{R}_+)$ as
`toL2HalfLine` of the continuous pointwise integral function `quasiResolventFn p q α z h`. -/
theorem quasiResolvent_eq_toL2HalfLine {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine)
    (hmem : MemLp (quasiResolventFn p q α z h) 2 halfLineMeasure :=
      (Lp.memLp (quasiResolvent hcoeff α hl2 z h)).ae_eq
        (coeFn_quasiResolvent_ae hcoeff α hl2 z h)) :
    quasiResolvent hcoeff α hl2 z h = toL2HalfLine hmem := by
  ext1
  exact (coeFn_quasiResolvent_ae hcoeff α hl2 z h).trans (coeFn_toL2HalfLine_ae hmem).symm

private lemma differentiable_regPhiL2_and_regThetaL2 {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) :
    Differentiable ℂ (regPhiL2 hcoeff α hl2) ∧ Differentiable ℂ (regThetaL2 hcoeff α hl2) := by
  have hrel : ∀ z₀ z : ℂ,
      let R₀ := quasiResolvent hcoeff α hl2 z₀
      let K : L2HalfLine →L[ℂ] L2HalfLine :=
        R₀ - (innerSL ℂ (regThetaL2 hcoeff α hl2 (starRingEnd ℂ z₀))).smulRight
          (regPhiL2 hcoeff α hl2 z₀)
      (1 - (z - z₀) • K) (regPhiL2 hcoeff α hl2 z) = regPhiL2 hcoeff α hl2 z₀ ∧
        (1 - (z - z₀) • K) (regThetaL2 hcoeff α hl2 z) = regThetaL2 hcoeff α hl2 z₀ := by
    intro z₀ z R₀ K
    have hsol_step : ∀ (u₀ u : L2HalfLine) (ũ₀ ũ ũ₀' ũ' : ℝ → ℂ),
        (u₀ : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ₀ →
        (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ →
        SturmLiouville.IsSol p q z₀ ũ₀ ũ₀' →
        SturmLiouville.IsSol p q z ũ ũ' →
        SturmLiouville.satisfiesBCZero α (ũ 0 - ũ₀ 0) (ũ' 0 - ũ₀' 0) →
        u - u₀ =
          (-((z - z₀) * ⟪regThetaL2 hcoeff α hl2 (starRingEnd ℂ z₀), u⟫_ℂ) +
            (match α with
            | SturmLiouville.BoundaryParam.finite _ => ũ 0 - ũ₀ 0
            | SturmLiouville.BoundaryParam.dirichlet => ũ' 0 - ũ₀' 0)) • regPhiL2 hcoeff α hl2 z₀ +
          (z - z₀) • R₀ u := by
      intro u₀ u ũ₀ ũ ũ₀' ũ' hu₀_ae hu_ae hsol₀ hsol hbc
      let v := u - u₀
      let v_tilde := ũ - ũ₀
      let v_tilde' := ũ' - ũ₀'
      let f : ℝ → ℂ := fun x ↦ -((q x : ℂ) + z₀) * v_tilde x - (z - z₀) * ũ x
      have hv_ae : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] v_tilde := by
        filter_upwards [Lp.coeFn_sub u u₀, hu_ae, hu₀_ae] with x hsub hx hx₀
        rw [hsub, Pi.sub_apply, hx, hx₀]; rfl
      have hv_tilde_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt v_tilde (v_tilde' x) (Set.Ici (0 : ℝ)) x :=
        fun x hx ↦ (hsol x hx).1.sub (hsol₀ x hx).1
      have hv_tilde'_cont : ContinuousOn v_tilde' (Set.Ici (0 : ℝ)) :=
        (hsol.continuousOn_u' hcoeff.continuousOn_p hcoeff.hp_pos).sub
          (hsol₀.continuousOn_u' hcoeff.continuousOn_p hcoeff.hp_pos)
      have hsol_ftc : ∀ {w w' : ℝ → ℂ} {ζ : ℂ}, SturmLiouville.IsSol p q ζ w w' →
          ∀ t ≥ 0, (p t : ℂ) * w' t - (p 0 : ℂ) * w' 0 =
            ∫ y in (0 : ℝ)..t, -((q y : ℂ) + ζ) * w y := by
        intro w w' ζ hw t ht0
        have hc1 : ContinuousOn (fun s ↦ (p s : ℂ) * w' s) (Set.Icc 0 t) :=
          ((Complex.continuous_ofReal.comp_continuousOn hcoeff.continuousOn_p).mul
            (hw.continuousOn_u' hcoeff.continuousOn_p hcoeff.hp_pos)).mono Icc_subset_Ici_self
        have hc2 : ContinuousOn (fun s ↦ -((q s : ℂ) + ζ) * w s) (Set.Icc 0 t) :=
          (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
            continuousOn_const).neg.mul hw.continuousOn_u).mono Icc_subset_Ici_self
        exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hc1
          (fun s hs ↦ ((hw s (Ioo_subset_Icc_self hs).1).2).mono_of_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi,
              by change (-1 : ℝ) < s; have hs0 : (0 : ℝ) < s := hs.1; linarith,
              fun r hr ↦ by
                change (0 : ℝ) ≤ r; have hs0 : (0 : ℝ) < s := hs.1
                have hsr : s < r := hr.2; linarith⟩))
          (hc2.intervalIntegrable_of_Icc ht0)).symm
      have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
        (((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
          continuousOn_const).neg.mul
          (hsol.continuousOn_u.sub hsol₀.continuousOn_u)).sub
          (continuousOn_const.mul hsol.continuousOn_u)
      have hf_int : ∀ b > 0, IntegrableOn f (Set.Icc 0 b) ∧
          ∀ t ∈ Set.Icc 0 b,
            (p t : ℂ) * v_tilde' t - (p 0 : ℂ) * v_tilde' 0 = ∫ y in (0 : ℝ)..t, f y := by
        intro b _
        refine ⟨(hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc, fun t ht ↦ ?_⟩
        have h1 := hsol_ftc hsol t ht.1
        have h0 := hsol_ftc hsol₀ t ht.1
        have hi1 : IntervalIntegrable (fun y ↦ -((q y : ℂ) + z) * ũ y) volume 0 t :=
          ((((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
            continuousOn_const).neg.mul hsol.continuousOn_u).mono
            Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
        have hi0 : IntervalIntegrable (fun y ↦ -((q y : ℂ) + z₀) * ũ₀ y) volume 0 t :=
          ((((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).add
            continuousOn_const).neg.mul hsol₀.continuousOn_u).mono
            Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
        have hsub := intervalIntegral.integral_sub hi1 hi0
        rw [← h1, ← h0] at hsub
        have hcongr : ∫ y in (0 : ℝ)..t, (-((q y : ℂ) + z) * ũ y - -((q y : ℂ) + z₀) * ũ₀ y) =
            ∫ y in (0 : ℝ)..t, f y :=
          intervalIntegral.integral_congr fun y _ ↦ by
            simp only [f, v_tilde, Pi.sub_apply]; ring
        rw [← hcongr, hsub]
        simp only [v_tilde', Pi.sub_apply]; ring
      have hw_ae : ((z₀ • v + (z - z₀) • u : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure]
          fun x ↦ -f x - (q x : ℂ) * v_tilde x := by
        filter_upwards [Lp.coeFn_add (z₀ • v) ((z - z₀) • u),
          Lp.coeFn_smul z₀ v, Lp.coeFn_smul (z - z₀) u, hv_ae, hu_ae]
          with x hadd hsm1 hsm2 hvx hux
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hvx, hux,
          smul_eq_mul, smul_eq_mul]
        simp only [f, v_tilde, Pi.sub_apply]; ring
      have hv_max : IsMaxPair p q α v (z₀ • v + (z - z₀) • u) :=
        ⟨v_tilde, v_tilde', f, hv_ae, hv_tilde_deriv, hv_tilde'_cont, hbc, hf_int, hw_ae⟩
      obtain ⟨y, hy1, hy2⟩ := (maxOp p q α).mem_graph_iff.mp
        ((mem_maxOp_graph_iff p q α _ _).mpr hv_max)
      have hv_dom : v ∈ (maxOp p q α).domain := by
        dsimp only at hy1; rw [← hy1]; exact y.property
      have hy_eq : y = ⟨v, hv_dom⟩ := Subtype.ext hy1
      have hv_eqn : (maxOp p q α) ⟨v, hv_dom⟩ - z₀ • v = (z - z₀) • u := by
        dsimp only at hy2
        rw [← hy_eq, hy2, add_comm, add_sub_cancel_right]
      have hdecomp := eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul hcoeff α hl2 z₀
        hv_dom hv_eqn
      set Γ := quasiResolventCoord hcoeff α hl2 z₀ v ((z - z₀) • u)
      have hR_smul : R₀ ((z - z₀) • u) = (z - z₀) • R₀ u := R₀.map_smul (z - z₀) u
      rw [hR_smul] at hdecomp
      have hae_diff :
          (fun x ↦ v_tilde x - (z - z₀) * quasiResolventFn p q α z₀ u x) =ᵐ[halfLineMeasure]
          fun x ↦ Γ * SturmLiouville.regPhi p q α z₀ x := by
        have hv_diff : (v - (z - z₀) • R₀ u : L2HalfLine) = Γ • regPhiL2 hcoeff α hl2 z₀ :=
          sub_eq_of_eq_add hdecomp
        have hcoe : ((v - (z - z₀) • R₀ u : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure]
            ((Γ • regPhiL2 hcoeff α hl2 z₀ : L2HalfLine) : ℝ → ℂ) := by
          rw [hv_diff]
        filter_upwards [hcoe, Lp.coeFn_sub v ((z - z₀) • R₀ u),
          Lp.coeFn_smul (z - z₀) (R₀ u), Lp.coeFn_smul Γ (regPhiL2 hcoeff α hl2 z₀),
          hv_ae, coeFn_quasiResolvent_ae hcoeff α hl2 z₀ u,
          coeFn_regPhiL2_ae hcoeff α hl2 z₀] with x hx hsub hsm1 hsm2 hvx hqx hφx
        rw [hsub, Pi.sub_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hvx, hqx, hφx,
          smul_eq_mul, smul_eq_mul] at hx
        exact hx
      have hcont_lhs :
          ContinuousOn (fun x ↦ v_tilde x - (z - z₀) * quasiResolventFn p q α z₀ u x)
          (Set.Ici (0 : ℝ)) :=
        (hsol.continuousOn_u.sub hsol₀.continuousOn_u).sub
          (continuousOn_const.mul (continuousOn_quasiResolventFn hcoeff α hl2 z₀ u))
      have hcont_rhs :
          ContinuousOn (fun x ↦ Γ * SturmLiouville.regPhi p q α z₀ x)
          (Set.Ici (0 : ℝ)) :=
        continuousOn_const.mul (SturmLiouville.isSol_regPhi hcoeff α z₀).continuousOn_u
      have heq_ici := eqOn_Ici_zero_of_ae_eq_halfLine hcont_lhs hcont_rhs hae_diff
      cases α with
      | finite a =>
        have h0 := heq_ici self_mem_Ici
        dsimp only [v_tilde, Pi.sub_apply] at h0
        rw [quasiResolventFn_zero hcoeff (.finite a) hl2 z₀ u,
          SturmLiouville.regPhi_finite_zero hcoeff a z₀, mul_one, one_mul] at h0
        have hΓ_val :
            Γ = -((z - z₀) * ⟪regThetaL2 hcoeff (.finite a) hl2 (starRingEnd ℂ z₀), u⟫_ℂ) +
              (ũ 0 - ũ₀ 0) := by linear_combination -h0
        rw [hΓ_val] at hdecomp
        exact hdecomp
      | dirichlet =>
        have hd_lhs : HasDerivWithinAt
            (fun x ↦ v_tilde x - (z - z₀) * quasiResolventFn p q .dirichlet z₀ u x)
            (v_tilde' 0 - (z - z₀) * quasiResolventFnDeriv p q .dirichlet z₀ u 0)
            (Set.Ici (0 : ℝ)) 0 :=
          (hv_tilde_deriv 0 self_mem_Ici).sub
            ((hasDerivWithinAt_quasiResolventFn hcoeff .dirichlet hl2 z₀ u
              self_mem_Ici).const_mul (z - z₀))
        have hd_rhs : HasDerivWithinAt
            (fun x ↦ Γ * SturmLiouville.regPhi p q .dirichlet z₀ x)
            (Γ * SturmLiouville.regPhiDeriv p q .dirichlet z₀ 0) (Set.Ici (0 : ℝ)) 0 :=
          (SturmLiouville.isSol_regPhi hcoeff .dirichlet z₀ 0 self_mem_Ici).1.const_mul Γ
        have heq_d : derivWithin
            (fun x ↦ v_tilde x - (z - z₀) * quasiResolventFn p q .dirichlet z₀ u x)
            (Set.Ici (0 : ℝ)) 0 =
            derivWithin (fun x ↦ Γ * SturmLiouville.regPhi p q .dirichlet z₀ x)
              (Set.Ici (0 : ℝ)) 0 :=
          derivWithin_congr heq_ici (heq_ici self_mem_Ici)
        rw [hd_lhs.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici),
          hd_rhs.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)] at heq_d
        dsimp only [v_tilde', Pi.sub_apply] at heq_d
        rw [quasiResolventFnDeriv_zero hcoeff .dirichlet hl2 z₀ u,
          SturmLiouville.regPhiDeriv_dirichlet_zero hcoeff z₀, mul_one, one_mul] at heq_d
        have hΓ_val :
            Γ = -((z - z₀) * ⟪regThetaL2 hcoeff .dirichlet hl2 (starRingEnd ℂ z₀), u⟫_ℂ) +
              (ũ' 0 - ũ₀' 0) := by linear_combination -heq_d
        rw [hΓ_val] at hdecomp
        exact hdecomp
    refine ⟨?_, ?_⟩
    · have hbc : SturmLiouville.satisfiesBCZero α
          (SturmLiouville.regPhi p q α z 0 - SturmLiouville.regPhi p q α z₀ 0)
          (SturmLiouville.regPhiDeriv p q α z 0 - SturmLiouville.regPhiDeriv p q α z₀ 0) := by
        simpa only [sub_eq_add_neg, neg_one_smul] using SturmLiouville.satisfiesBCZero_add
          (SturmLiouville.satisfiesBCZero_regPhi hcoeff α z)
          (SturmLiouville.satisfiesBCZero_smul (-1 : ℂ)
            (SturmLiouville.satisfiesBCZero_regPhi hcoeff α z₀))
      have hsub := hsol_step (regPhiL2 hcoeff α hl2 z₀) (regPhiL2 hcoeff α hl2 z)
        (SturmLiouville.regPhi p q α z₀) (SturmLiouville.regPhi p q α z)
        (SturmLiouville.regPhiDeriv p q α z₀) (SturmLiouville.regPhiDeriv p q α z)
        (coeFn_regPhiL2_ae hcoeff α hl2 z₀) (coeFn_regPhiL2_ae hcoeff α hl2 z)
        (SturmLiouville.isSol_regPhi hcoeff α z₀) (SturmLiouville.isSol_regPhi hcoeff α z) hbc
      have hterm0 : (match α, hl2 with
          | .finite _, _ => SturmLiouville.regPhi p q α z 0 - SturmLiouville.regPhi p q α z₀ 0
          | .dirichlet, _ =>
            SturmLiouville.regPhiDeriv p q α z 0 -
              SturmLiouville.regPhiDeriv p q α z₀ 0) = 0 := by
        cases α with
        | finite a => simp [SturmLiouville.regPhi_finite_zero hcoeff a]
        | dirichlet => simp [SturmLiouville.regPhiDeriv_dirichlet_zero hcoeff]
      rw [hterm0, add_zero] at hsub
      rw [sub_apply, one_apply_eq_self, smul_apply]
      dsimp only [K]
      rw [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_sub,
        smul_smul, neg_smul] at *
      have hid := eq_add_of_sub_eq hsub
      nth_rw 1 [hid]
      module
    · have hbc : SturmLiouville.satisfiesBCZero α
          (SturmLiouville.regTheta p q α z 0 - SturmLiouville.regTheta p q α z₀ 0)
          (SturmLiouville.regThetaDeriv p q α z 0 - SturmLiouville.regThetaDeriv p q α z₀ 0) := by
        cases α with
        | finite a =>
          simp [SturmLiouville.regTheta_finite_zero hcoeff a,
            SturmLiouville.regThetaDeriv_finite_zero hcoeff a]
        | dirichlet =>
          simp [SturmLiouville.regTheta_dirichlet_zero hcoeff,
            SturmLiouville.regThetaDeriv_dirichlet_zero hcoeff]
      have hsub := hsol_step (regThetaL2 hcoeff α hl2 z₀) (regThetaL2 hcoeff α hl2 z)
        (SturmLiouville.regTheta p q α z₀) (SturmLiouville.regTheta p q α z)
        (SturmLiouville.regThetaDeriv p q α z₀) (SturmLiouville.regThetaDeriv p q α z)
        (coeFn_regThetaL2_ae hcoeff α hl2 z₀) (coeFn_regThetaL2_ae hcoeff α hl2 z)
        (SturmLiouville.isSol_regTheta hcoeff α z₀) (SturmLiouville.isSol_regTheta hcoeff α z) hbc
      have hterm0 : (match α, hl2 with
          | .finite _, _ => SturmLiouville.regTheta p q α z 0 - SturmLiouville.regTheta p q α z₀ 0
          | .dirichlet, _ =>
            SturmLiouville.regThetaDeriv p q α z 0 -
              SturmLiouville.regThetaDeriv p q α z₀ 0) = 0 := by
        cases α with
        | finite a => simp [SturmLiouville.regTheta_finite_zero hcoeff a]
        | dirichlet => simp [SturmLiouville.regThetaDeriv_dirichlet_zero hcoeff]
      rw [hterm0, add_zero] at hsub
      rw [sub_apply, one_apply_eq_self, smul_apply]
      dsimp only [K]
      rw [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_sub,
        smul_smul, neg_smul] at *
      have hid := eq_add_of_sub_eq hsub
      nth_rw 1 [hid]
      module
  have hdiff_gen : ∀ (f : ℂ → L2HalfLine),
      (∀ z₀, ∃ K : L2HalfLine →L[ℂ] L2HalfLine,
        ∀ z, (1 - (z - z₀) • K) (f z) = f z₀) → Differentiable ℂ f := by
    intro f hK z₀
    obtain ⟨K, hK_eq⟩ := hK z₀
    let T : ℂ → (L2HalfLine →L[ℂ] L2HalfLine) := fun z ↦ 1 - (z - z₀) • K
    have hT_diff : DifferentiableAt ℂ T z₀ :=
      (differentiableAt_const _).sub (((differentiableAt_id.sub_const z₀).smul_const K))
    have hT0_unit : IsUnit (T z₀) := by
      simp only [T, sub_self, zero_smul, sub_zero]
      exact isUnit_one
    have hinv_diff : DifferentiableAt ℂ (fun z ↦ (T z)⁻¹ʳ) z₀ := hT_diff.inverse hT0_unit
    have hloc : ∀ᶠ z in 𝓝 z₀, f z = (T z)⁻¹ʳ (f z₀) := by
      have hnhds : {z | IsUnit (T z)} ∈ 𝓝 z₀ :=
        hT_diff.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hT0_unit)
      filter_upwards [hnhds] with z hz
      have h1 : (T z)⁻¹ʳ (T z (f z)) = (T z)⁻¹ʳ (f z₀) :=
        congrArg (fun x ↦ (T z)⁻¹ʳ x) (hK_eq z)
      have hmul_ring : (T z)⁻¹ʳ * T z = 1 :=
        Ring.inverse_mul_cancel (M₀ := L2HalfLine →L[ℂ] L2HalfLine) (T z) hz
      have hmul := congrArg (fun S : L2HalfLine →L[ℂ] L2HalfLine ↦ S.toFun (f z)) hmul_ring
      exact hmul.symm.trans h1
    have hinv_apply : DifferentiableAt ℂ (fun z ↦ (T z)⁻¹ʳ (f z₀)) z₀ :=
      hinv_diff.clm_apply (differentiableAt_const (f z₀))
    exact hinv_apply.congr_of_eventuallyEq hloc
  refine ⟨hdiff_gen (regPhiL2 hcoeff α hl2) (fun z₀ ↦ ⟨_, fun z ↦ (hrel z₀ z).1⟩),
    hdiff_gen (regThetaL2 hcoeff α hl2) (fun z₀ ↦ ⟨_, fun z ↦ (hrel z₀ z).2⟩)⟩

/-- Entire dependence of the quasiresolvent $z \mapsto \mathcal{R}(z) \in
\mathcal{B}(L^2(\mathbb{R}_+))$ on $z \in \mathbb{C}$. -/
theorem differentiable_quasiResolvent {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) :
    Differentiable ℂ (fun z ↦ quasiResolvent hcoeff α hl2 z) := by
  obtain ⟨hφ_diff, hθ_diff⟩ := differentiable_regPhiL2_and_regThetaL2 hcoeff α hl2
  exact differentiable_quasiResolvent_of_reg hcoeff α hl2 hφ_diff hθ_diff


end

end

end Papers.arxiv_2106_04196
