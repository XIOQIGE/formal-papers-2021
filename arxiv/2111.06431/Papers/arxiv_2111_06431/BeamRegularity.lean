module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexInterval.SecondOrder
public import Papers.arxiv_2111_06431.BeamOperator

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Second-Order Elliptic Regularity, `H₀²(-1, 1; ℂ)` Embedding, and Sobolev Bridge (Section 2)

This module establishes the embedding `H₀²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`, the second-order
weak-to-strong elliptic regularity lemma on `(-1, 1)`, and the canonical `Sobolev.W22Complex`
bridge equivalences used to characterize the domain `𝒟(𝒜)` and construct the resolvent of the
Kelvin–Voigt beam operator in Section 2 of Fathi Hassine, *Stabilization for
Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping* (`arXiv:2111.06431v1`).

## Main declarations

* `Papers.arxiv_2111_06431.beamL2_norm_sq`: `L²(-1, 1; ℂ)` squared norm as an integral on
  `(-1, 1)`.
* `Papers.arxiv_2111_06431.beamH2ToL2CLM`: continuous linear embedding
  `H₀²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`.
* `Papers.arxiv_2111_06431.surjective_of_re_inner_ge_sq`: Lax–Milgram surjectivity for coercive
  bounded linear operators on complex Hilbert spaces.
* `Papers.arxiv_2111_06431.exists_isBeamH2Pair_of_pairing_eq`: weak-to-strong `H²(-1, 1; ℂ)`
  regularity from weak pairing against `H₀²(-1, 1; ℂ)` test functions.
* `Papers.arxiv_2111_06431.beamW22ZeroSubmodule`,
  `Papers.arxiv_2111_06431.BeamW22ZeroSub`,
  `Papers.arxiv_2111_06431.beamH2ZeroEquivW22Zero`,
  `Papers.arxiv_2111_06431.beamH2ZeroEquivW22Zero_secondDeriv`,
  `Papers.arxiv_2111_06431.isInBeamH2_iff_exists_w22Complex`: canonical `Sobolev.W22Complex`
  Sobolev space equivalences.

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 2, `(2.2)`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open MeasureTheory Complex Real Set Filter Topology intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

section Helpers

private lemma integrable_beamL2 (g : BeamL2) :
    IntegrableOn (fun x : ℝ ↦ (g : ℝ → ℂ) x) (Ioo (-1 : ℝ) 1) volume :=
  (Lp.memLp g).integrable one_le_two

private lemma intervalIntegrable_beamL2 (g : BeamL2) :
    IntervalIntegrable (fun x : ℝ ↦ (g : ℝ → ℂ) x) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr (integrable_beamL2 g)

private lemma intervalIntegrable_mul_star_beamL2 (f g : BeamL2) :
    IntervalIntegrable (fun x : ℝ ↦ f x * star (g x)) volume (-1) 1 :=
  TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num)
    (TauCeti.isInL2Interval_iff.mpr (Lp.memLp f))
    (TauCeti.isInL2Interval_iff.mpr (Lp.memLp g))

/-- Squared norm identity on `L²(-1, 1; ℂ)`. -/
theorem beamL2_norm_sq (f : BeamL2) :
    ‖f‖ ^ 2 = ∫ x in Ioo (-1 : ℝ) 1, ‖f x‖ ^ 2 := by
  have h := @inner_self_eq_norm_sq_to_K ℂ BeamL2 _ _ _ f
  rw [L2.inner_def] at h
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f))
  simp only [Complex.ofRealCLM_apply] at hcomm
  have hcongr : ∫ x : ℝ, ⟪f x, f x⟫_ℂ ∂beamMeasure =
      ∫ x : ℝ, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂beamMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hcongr, hcomm] at h
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow] at h
  exact (Complex.ofReal_injective h).symm

private lemma continuousOn_primitive_beamL2 (g : BeamL2) :
    ContinuousOn (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (g : ℝ → ℂ) s) (Icc (-1) 1) := by
  have hicc : IntegrableOn (fun x : ℝ ↦ (g : ℝ → ℂ) x) (uIcc (-1) 1) volume := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (integrable_beamL2 g).congr_set_ae Ioo_ae_eq_Icc.symm
  exact uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸
    intervalIntegral.continuousOn_primitive_interval hicc

private lemma isInH1Interval_primitive_beamL2 (g : BeamL2) :
    TauCeti.IsInH1Interval (-1) 1 (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (g : ℝ → ℂ) s) :=
  TauCeti.isInH1Interval_of_integral_eq_sub (continuousOn_primitive_beamL2 g) (Lp.memLp g)
    fun _ _ ↦ by rw [intervalIntegral.integral_same, sub_zero]

private lemma deriv_primitive_beamL2_ae_eq (g : BeamL2) :
    deriv (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (g : ℝ → ℂ) s) =ᵐ[beamMeasure] (g : ℝ → ℂ) := by
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (g : ℝ → ℂ) s) (fun x : ℝ ↦ (g : ℝ → ℂ) x) 1 :=
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := (-1 : ℝ)) (b := 1)
      (integrable_beamL2 g)).congr_ae (Eventually.of_forall fun _ ↦ rfl)
  exact ((isInH1Interval_primitive_beamL2 g).ae_eq_deriv hweak).symm

/-- Pointwise bound `‖u(x)‖ ≤ 2 ‖1‖_{L²} ‖u‖_{H₀²}` on `[-1, 1]`. -/
theorem norm_toFun_le (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖u.toFun x‖ ≤ 2 * ‖beamConstOneL2‖ * ‖u‖ := by
  rw [u.toFun_eq_integral_sub hx]
  have hint : IntervalIntegrable (fun s : ℝ ↦ ((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s)
      volume (-1) x :=
    ((intervalIntegrable_beamL2 u.1).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hx.2)).continuousOn_mul (by fun_prop)
  have hnorm_mem : MemLp (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) 2 beamMeasure := by
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) beamMeasure :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (Lp.memLp u.1).aestronglyMeasurable.norm
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1)
  let norm_u_l2 : BeamL2 := MemLp.toLp (fun s : ℝ ↦ ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ)) hnorm_mem
  have hL1 : ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ ≤ ‖beamConstOneL2‖ * ‖u‖ := by
    have hinner :
        (⟪norm_u_l2, beamConstOneL2⟫_ℂ).re = ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((Lp.memLp u.1).integrable one_le_two).norm
      change ∫ s in Ioo (-1 : ℝ) 1, Complex.ofRealCLM ‖(u.1 : BeamL2) s‖ =
          Complex.ofRealCLM (∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖) at hcomm
      simp only [Complex.ofRealCLM_apply] at hcomm
      have h_eq_c : ⟪norm_u_l2, beamConstOneL2⟫_ℂ =
          ∫ s in Ioo (-1 : ℝ) 1, ((‖(u.1 : BeamL2) s‖ : ℝ) : ℂ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hnorm_mem,
          MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with s hs1 hs2
        rw [RCLike.inner_apply, hs1]
        have hc1 : (beamConstOneL2 : BeamL2) s = 1 := hs2
        rw [hc1]
        simp
      rw [h_eq_c, hcomm, Complex.ofReal_re]
    have hcs : (⟪norm_u_l2, beamConstOneL2⟫_ℂ).re ≤ ‖norm_u_l2‖ * ‖beamConstOneL2‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hnorm_eq : ‖norm_u_l2‖ = ‖u‖ := by
      have hsq : ‖norm_u_l2‖ ^ 2 = ‖(u.1 : BeamL2)‖ ^ 2 := by
        rw [beamL2_norm_sq, beamL2_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hnorm_mem] with s hs
        rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsub : ‖(u.1 : BeamL2)‖ = ‖u‖ := rfl
      rw [hsub] at hsq
      nlinarith [norm_nonneg norm_u_l2, norm_nonneg u]
    rw [← hinner]
    exact hcs.trans_eq (by rw [hnorm_eq, mul_comm])
  calc ‖∫ s in (-1 : ℝ)..x, ((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s‖
      ≤ ∫ s in (-1 : ℝ)..x, ‖((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ s in (-1 : ℝ)..x, 2 * ‖(u.1 : BeamL2) s‖ := by
        refine intervalIntegral.integral_mono_on hx.1 hint.norm
          ((intervalIntegrable_beamL2 u.1).norm.const_mul 2 |>.mono_set (by
            rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            exact Icc_subset_Icc_right hx.2)) fun s hs ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hx.1, hx.2]
    _ ≤ ∫ s in (-1 : ℝ)..1, 2 * ‖(u.1 : BeamL2) s‖ := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_mono_set
          (IntegrableOn.congr_set_ae ((integrable_beamL2 u.1).norm.const_mul 2) Ioo_ae_eq_Ioc.symm)
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hx.2⟩)
    _ = 2 * ∫ s in Ioo (-1 : ℝ) 1, ‖(u.1 : BeamL2) s‖ := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_const_mul]
    _ ≤ 2 * (‖beamConstOneL2‖ * ‖u‖) := mul_le_mul_of_nonneg_left hL1 zero_le_two
    _ = 2 * ‖beamConstOneL2‖ * ‖u‖ := by ring

/-- `L²(-1, 1; ℂ)` bound `‖u‖_{L²} ≤ 4 ‖1‖_{L²} ‖u‖_{H₀²}`. -/
theorem norm_toBeamL2_le (u : BeamH2Zero) :
    ‖u.toBeamL2‖ ≤ 4 * ‖beamConstOneL2‖ * ‖u‖ := by
  have hsq_int : IntegrableOn (fun x : ℝ ↦ ‖u.toFun x‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    ((u.continuousOn_toFun.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hL2 : ‖u.toBeamL2‖ ^ 2 ≤ (4 * ‖beamConstOneL2‖ * ‖u‖) ^ 2 := by
    rw [beamL2_norm_sq]
    have hae : (fun x : ℝ ↦ ‖u.toBeamL2 x‖ ^ 2) =ᵐ[beamMeasure] fun x ↦ ‖u.toFun x‖ ^ 2 := by
      filter_upwards [u.toBeamL2_ae_eq] with x hx; rw [hx]
    rw [integral_congr_ae hae]
    calc ∫ x in Ioo (-1 : ℝ) 1, ‖u.toFun x‖ ^ 2
        ≤ ∫ _ in Ioo (-1 : ℝ) 1, (2 * ‖beamConstOneL2‖ * ‖u‖) ^ 2 := by
          refine setIntegral_mono_on hsq_int (integrableOn_const (by simp)) measurableSet_Ioo
            fun x hx ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_toFun_le u (Ioo_subset_Icc_self hx)) 2
      _ = 2 * (2 * ‖beamConstOneL2‖ * ‖u‖) ^ 2 := by
          simp only [MeasureTheory.integral_const, Measure.real]
          norm_num
      _ ≤ (4 * ‖beamConstOneL2‖ * ‖u‖) ^ 2 := by
          nlinarith [sq_nonneg (‖beamConstOneL2‖ * ‖u‖)]
  have hrhs_nn : 0 ≤ 4 * ‖beamConstOneL2‖ * ‖u‖ := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg u.toBeamL2]

/-- Continuous embedding `H₀²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)` sending `u ↦ u`. -/
@[expose]
def beamH2ToL2CLM : BeamH2Zero →L[ℂ] BeamL2 :=
  LinearMap.mkContinuous
    { toFun := BeamH2Zero.toBeamL2
      map_add' := BeamH2Zero.toBeamL2_add
      map_smul' := BeamH2Zero.toBeamL2_smul }
    (4 * ‖beamConstOneL2‖)
    norm_toBeamL2_le

/-- Surjectivity of a coercive bounded linear operator on a complex Hilbert space. -/
theorem surjective_of_re_inner_ge_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re) :
    Function.Surjective T := by
  have hbound : ∀ x : H, c * ‖x‖ ≤ ‖T x‖ := fun x ↦ by
    have h1 : c * ‖x‖ ^ 2 ≤ ‖T x‖ * ‖x‖ :=
      (hcoerc x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      nlinarith
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose x hx using hu
    change ∀ n : ℕ, T (x n) = u n at hx
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : c * dist (x m) (x n) < c * ε := by
        rw [dist_eq_norm]
        calc c * ‖x m - x n‖ ≤ ‖T (x m - x n)‖ := hbound _
          _ = dist (u m) (u n) := by rw [map_sub, hx m, hx n, dist_eq_norm]
          _ < c * ε := hN m hm n hn
      exact lt_of_mul_lt_mul_left hd hc.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x₀, tendsto_nhds_unique ((T.continuous.tendsto x₀).comp hx₀)
      (hlim.congr fun n ↦ (hx n).symm)⟩
  have horth : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h0 : ⟪T y, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ y).mp hy (T y) ⟨y, rfl⟩
    have hle := hcoerc y
    rw [h0, Complex.zero_re] at hle
    have hy0 : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg y]) (norm_nonneg y))
  have : CompleteSpace (LinearMap.range T.toLinearMap) := hclosed.completeSpace_coe
  intro y
  obtain ⟨u, hu, v, hv, rfl⟩ := (LinearMap.range T.toLinearMap).exists_add_mem_mem_orthogonal y
  rw [horth, Submodule.mem_bot] at hv
  subst hv
  simpa using hu

end Helpers

section Regularity

/-- **Second-order weak-to-strong regularity on `(-1, 1)`**:
if `M₀, g ∈ L²(-1, 1; ℂ)` satisfy `∫_{-1}^1 M₀ w''* = ∫_{-1}^1 g w*` for every
`w ∈ H₀²(-1, 1; ℂ)`, then `M₀` agrees almost everywhere with a function `M` having
`IsBeamH2Pair M M'` and `deriv M' = g` a.e. -/
theorem exists_isBeamH2Pair_of_pairing_eq
    {M₀ g : BeamL2}
    (hpair : ∀ w : BeamH2Zero,
      ∫ x in Ioo (-1 : ℝ) 1, M₀ x * star ((w.1 : BeamL2) x) =
        ∫ x in Ioo (-1 : ℝ) 1, g x * star (w.toFun x)) :
    ∃ M M' : ℝ → ℂ, IsBeamH2Pair M M' ∧ M =ᵐ[beamMeasure] M₀ ∧ deriv M' =ᵐ[beamMeasure] g := by
  let G₁ : ℝ → ℂ := fun x ↦ ∫ s in (-1 : ℝ)..x, (g : ℝ → ℂ) s
  let G₂ : ℝ → ℂ := fun x ↦ ∫ t in (-1 : ℝ)..x, G₁ t
  have hG₁ : TauCeti.IsInH1Interval (-1) 1 G₁ := isInH1Interval_primitive_beamL2 g
  have hG₁_deriv : deriv G₁ =ᵐ[beamMeasure] (g : ℝ → ℂ) := deriv_primitive_beamL2_ae_eq g
  have hG₂_deriv_pt : ∀ x ∈ Ioo (-1) 1, HasDerivAt G₂ (G₁ x) x := fun x hx ↦ by
    have hcont := continuousOn_primitive_beamL2 g
    have hint : IntervalIntegrable G₁ volume (-1) 1 := hcont.intervalIntegrable_of_Icc (by norm_num)
    exact intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right hx.2.le))
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hG₂ : TauCeti.IsInH1Interval (-1) 1 G₂ :=
    TauCeti.isInH1Interval_of_hasDerivAt_off_countable
      (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸
        intervalIntegral.continuousOn_primitive_interval (by
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact (continuousOn_primitive_beamL2 g).integrableOn_Icc))
      countable_empty (fun x hx ↦ hG₂_deriv_pt x hx.1)
      (TauCeti.isInL2Interval_iff.mp hG₁.isInL2Interval)
  have hpG : IsBeamH2Pair G₂ G₁ :=
    ⟨fun x hx ↦ by dsimp only [G₂]; rw [intervalIntegral.integral_same, zero_add], hG₁⟩
  have hG₂_pair : ∀ w : BeamH2Zero,
      ∫ x in Ioo (-1 : ℝ) 1, G₂ x * star ((w.1 : BeamL2) x) =
        ∫ x in Ioo (-1 : ℝ) 1, g x * star (w.toFun x) := by
    intro w
    have hibp1 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
      (by norm_num) hG₁ w.isInH1ZeroInterval_toFun
    have hibp2 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
      (by norm_num) hG₂ w.isInH1ZeroInterval_derivFun
    have h1 : ∫ t in (-1 : ℝ)..1, g t * star (w.toFun t) =
        -∫ t in (-1 : ℝ)..1, G₁ t * star (w.derivFun t) := by
      have hae1 : ∀ᵐ t ∂volume, t ∈ uIoc (-1) 1 →
          g t * star (w.toFun t) = deriv G₁ t * star (w.toFun t) := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [hG₁_deriv] with t ht; rw [ht]
      rw [intervalIntegral.integral_congr_ae hae1, hibp1]
      congr 1
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [(w.hasDerivAt_toFun ht).deriv]
    have h2 : ∫ t in (-1 : ℝ)..1, G₁ t * star (w.derivFun t) =
        -∫ t in (-1 : ℝ)..1, G₂ t * star ((w.1 : BeamL2) t) := by
      have hsub : ∫ t in (-1 : ℝ)..1, G₁ t * star (w.derivFun t) =
          ∫ t in (-1 : ℝ)..1, deriv G₂ t * star (w.derivFun t) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [(hG₂_deriv_pt t ht).deriv]
      rw [hsub, hibp2]
      congr 1
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [w.deriv_derivFun_ae_eq] with t ht; rw [ht]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      h1, h2, neg_neg]
  have hG₂_memLp : MemLp G₂ 2 beamMeasure := TauCeti.isInL2Interval_iff.mp hG₂.isInL2Interval
  let D : BeamL2 := M₀ - MemLp.toLp G₂ hG₂_memLp
  have hD_ae : (D : ℝ → ℂ) =ᵐ[beamMeasure] fun x ↦ M₀ x - G₂ x := by
    filter_upwards [Lp.coeFn_sub M₀ (MemLp.toLp G₂ hG₂_memLp),
      MemLp.coeFn_toLp hG₂_memLp] with x h1 h2
    change (M₀ - MemLp.toLp G₂ hG₂_memLp : BeamL2) x = M₀ x - G₂ x
    rw [h1, Pi.sub_apply, h2]
  have hD_orth : ∀ w : BeamH2Zero,
      ∫ x in Ioo (-1 : ℝ) 1, D x * star ((w.1 : BeamL2) x) = 0 := by
    intro w
    have hae : (fun x : ℝ ↦ D x * star ((w.1 : BeamL2) x)) =ᵐ[beamMeasure]
        fun x ↦ M₀ x * star ((w.1 : BeamL2) x) - G₂ x * star ((w.1 : BeamL2) x) := by
      filter_upwards [hD_ae] with x hx; rw [hx, sub_mul]
    have hiM : Integrable (fun x : ℝ ↦ M₀ x * star ((w.1 : BeamL2) x)) beamMeasure :=
      (Lp.memLp M₀).integrable_mul (Lp.memLp w.1).star
    have hiG : Integrable (fun x : ℝ ↦ G₂ x * star ((w.1 : BeamL2) x)) beamMeasure :=
      hG₂_memLp.integrable_mul (Lp.memLp w.1).star
    rw [integral_congr_ae hae, MeasureTheory.integral_sub hiM hiG, hpair w, hG₂_pair w, sub_self]
  let η : ℝ → ℂ := TauCeti.quarticBump (-1) 1
  have hη : TauCeti.IsInH1ZeroInterval (-1) 1 η :=
    TauCeti.isInH1ZeroInterval_quarticBump (by norm_num) (by norm_num) (by norm_num)
  set Iη : ℂ := ∫ t in (-1 : ℝ)..1, η t
  have hIη_ne : Iη ≠ 0 := by
    intro h0
    have hre0 : (∫ t in (-1 : ℝ)..1, η t).re = 0 := by
      change Iη.re = 0; rw [h0, Complex.zero_re]
    have hint : IntervalIntegrable η volume (-1) 1 :=
      hη.isInH1Interval.isInL2Interval.intervalIntegrable (by norm_num)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply, hre0] at hcomm
    have hpos : 0 < ∫ t in (-1 : ℝ)..1, (η t).re := by
      refine intervalIntegral.integral_pos (by norm_num)
        (Complex.continuous_re.comp_continuousOn hη.isInH1Interval.continuousOn)
        (fun t _ ↦ ?_) ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      · by_cases ht : t ∈ Icc (-1 : ℝ) 1
        · dsimp only [η]
          rw [TauCeti.quarticBump_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn ht).elim),
            Complex.ofReal_re]
          exact sq_nonneg _
        · dsimp only [η]
          rw [TauCeti.quarticBump_eq_zero_of_notMem ht, Complex.zero_re]
      · dsimp only [η]
        rw [TauCeti.quarticBump_apply,
          ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨by norm_num, by norm_num⟩).elim),
          Complex.ofReal_re]
        norm_num
    linarith
  set Cη : ℂ := ∫ t in (-1 : ℝ)..1, D t * star (deriv η t)
  set c₁ : ℂ := (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, D t
  set c₂ : ℂ := -(Cη / star Iη)
  let F_l2 : BeamL2 := D - c₁ • beamConstOneL2 - c₂ • beamCoordL2
  have hF_ae : (F_l2 : ℝ → ℂ) =ᵐ[beamMeasure] fun x ↦ D x - c₁ - c₂ * (x : ℂ) := by
    filter_upwards [Lp.coeFn_sub (D - c₁ • beamConstOneL2) (c₂ • beamCoordL2),
      Lp.coeFn_sub D (c₁ • beamConstOneL2), Lp.coeFn_smul c₁ beamConstOneL2,
      Lp.coeFn_smul c₂ beamCoordL2, MemLp.coeFn_toLp (memLp_const (1 : ℂ)),
      MemLp.coeFn_toLp memLp_coord_beamMeasure] with x h1 h2 h3 h4 h5 h6
    change (D - c₁ • beamConstOneL2 - c₂ • beamCoordL2 : BeamL2) x = D x - c₁ - c₂ * (x : ℂ)
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul,
      h4, Pi.smul_apply, smul_eq_mul]
    have hc1 : (beamConstOneL2 : BeamL2) x = 1 := h5
    have hc2 : (beamCoordL2 : BeamL2) x = (x : ℂ) := h6
    rw [hc1, hc2]; ring
  have hF_int_zero : ∫ t in (-1 : ℝ)..1, F_l2 t = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hF_ae]
    have hi1 : IntegrableOn (fun x : ℝ ↦ D x - c₁) (Ioo (-1 : ℝ) 1) volume :=
      (integrable_beamL2 D).sub (integrableOn_const (by simp))
    have hi2 : IntegrableOn (fun x : ℝ ↦ c₂ * (x : ℂ)) (Ioo (-1 : ℝ) 1) volume :=
      ((integrable_beamL2 beamCoordL2).congr_fun_ae
        (MemLp.coeFn_toLp memLp_coord_beamMeasure)).const_mul c₂
    rw [MeasureTheory.integral_sub hi1 hi2,
      MeasureTheory.integral_sub (integrable_beamL2 D) (integrableOn_const (by simp))]
    have hconst : ∫ _ in Ioo (-1 : ℝ) 1, c₁ = 2 * c₁ := by
      simp only [MeasureTheory.integral_const, Measure.real]
      norm_num
    have hcoord : ∫ x in Ioo (-1 : ℝ) 1, (x : ℂ) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
        (intervalIntegrable_id (μ := volume) (a := (-1 : ℝ)) (b := 1))
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]; simp
    rw [hconst, MeasureTheory.integral_const_mul, hcoord, mul_zero, sub_zero,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    dsimp only [c₁]; ring
  have hF_orth : ∀ ψ : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-1) 1 ψ →
      ∫ t in (-1 : ℝ)..1, F_l2 t * star (ψ t) = 0 := by
    intro ψ hψ
    set mψ : ℂ := (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, ψ t
    have hψ_memLp : MemLp ψ 2 beamMeasure :=
      TauCeti.isInL2Interval_iff.mp hψ.isInH1Interval.isInL2Interval
    let ψ₀_l2 : BeamL2 := MemLp.toLp ψ hψ_memLp - mψ • beamConstOneL2
    have hψ₀_ae : (ψ₀_l2 : ℝ → ℂ) =ᵐ[beamMeasure] fun t ↦ ψ t - mψ := by
      filter_upwards [Lp.coeFn_sub (MemLp.toLp ψ hψ_memLp) (mψ • beamConstOneL2),
        MemLp.coeFn_toLp hψ_memLp, Lp.coeFn_smul mψ beamConstOneL2,
        MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with t h1 h2 h3 h4
      change (MemLp.toLp ψ hψ_memLp - mψ • beamConstOneL2 : BeamL2) t = ψ t - mψ
      rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
      have hc1 : (beamConstOneL2 : BeamL2) t = 1 := h4
      rw [hc1, mul_one]
    let φ : ℝ → ℂ := fun x ↦ ∫ t in (-1 : ℝ)..x, (ψ₀_l2 : ℝ → ℂ) t
    have hφ_h1 : TauCeti.IsInH1Interval (-1) 1 φ := isInH1Interval_primitive_beamL2 ψ₀_l2
    have hφ_neg1 : φ (-1) = 0 := intervalIntegral.integral_same
    have hφ_one : φ 1 = 0 := by
      dsimp only [φ]
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hψ₀_ae,
        MeasureTheory.integral_sub hψ.isInH1Interval.isInL2Interval.integrableOn
          (integrableOn_const (by simp))]
      have hconst : ∫ _ in Ioo (-1 : ℝ) 1, mψ = 2 * mψ := by
        simp only [MeasureTheory.integral_const, Measure.real]
        norm_num
      rw [hconst, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      dsimp only [mψ]; ring
    have hφ : TauCeti.IsInH1ZeroInterval (-1) 1 φ :=
      TauCeti.isInH1ZeroInterval_iff.mpr ⟨hφ_h1, hφ_neg1, hφ_one⟩
    set αψ : ℂ := (∫ t in (-1 : ℝ)..1, φ t) / Iη
    let φ₀ : ℝ → ℂ := fun x ↦ φ x - αψ * η x
    have hφ₀ : TauCeti.IsInH1ZeroInterval (-1) 1 φ₀ := by
      convert hφ.sub (hη.const_smul αψ) using 1
    have hφ₀_mean : ∫ t in (-1 : ℝ)..1, φ₀ t = 0 := by
      have hi1 : IntervalIntegrable φ volume (-1) 1 :=
        hφ.isInH1Interval.isInL2Interval.intervalIntegrable (by norm_num)
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ αψ * η t) volume (-1) 1 :=
        (hη.isInH1Interval.isInL2Interval.intervalIntegrable (by norm_num)).const_mul αψ
      dsimp only [φ₀]
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      dsimp only [αψ]
      rw [div_mul_cancel₀ _ hIη_ne, sub_self]
    let w_d2 : BeamH2Zero :=
      ⟨MemLp.toLp (deriv φ₀) hφ₀.isInH1Interval.memLp_deriv, by
        change MemLp.toLp (deriv φ₀) _ ∈ LinearMap.ker beamMomentZeroCLM.toLinearMap
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentZeroCLM_apply,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
        have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
            (MemLp.toLp (deriv φ₀) hφ₀.isInH1Interval.memLp_deriv : BeamL2) t = deriv φ₀ t := by
          rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact MemLp.coeFn_toLp hφ₀.isInH1Interval.memLp_deriv
        have hφ₀_ends := (TauCeti.isInH1ZeroInterval_iff.mp hφ₀).2
        rw [intervalIntegral.integral_congr_ae hae,
          hφ₀.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩,
          hφ₀_ends.1, hφ₀_ends.2, sub_self], by
        change MemLp.toLp (deriv φ₀) _ ∈ LinearMap.ker beamMomentOneCLM.toLinearMap
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentOneCLM_apply,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
        have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
            (t : ℂ) * (MemLp.toLp (deriv φ₀) hφ₀.isInH1Interval.memLp_deriv : BeamL2) t =
              deriv φ₀ t * star ((t : ℂ)) := by
          rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          filter_upwards [MemLp.coeFn_toLp hφ₀.isInH1Interval.memLp_deriv] with t ht
          rw [ht, Complex.star_def, Complex.conj_ofReal, mul_comm]
        have hcoord_h1 : TauCeti.IsInH1Interval (-1) 1 (fun t : ℝ ↦ (t : ℂ)) :=
          TauCeti.isInH1Interval_of_contDiff
            (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t))
        have hibp := TauCeti.integral_deriv_mul_star_eq_sub (a := (-1 : ℝ)) (b := 1)
          (by norm_num) hφ₀.isInH1Interval hcoord_h1
        have hφ₀_ends := (TauCeti.isInH1ZeroInterval_iff.mp hφ₀).2
        rw [intervalIntegral.integral_congr_ae hae, hibp, hφ₀_ends.1, hφ₀_ends.2]
        simp only [zero_mul, sub_self, zero_sub]
        have hae2 : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
            φ₀ t * star (deriv (fun s : ℝ ↦ (s : ℂ)) t) = φ₀ t := by
          refine Eventually.of_forall fun t _ ↦ ?_
          have hd : deriv (fun s : ℝ ↦ (s : ℂ)) t = 1 :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).deriv
          rw [hd, star_one, mul_one]
        rw [intervalIntegral.integral_congr_ae hae2, hφ₀_mean, neg_zero]⟩
    have hDw := hD_orth w_d2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)] at hDw
    have hD_φ₀ : ∫ t in (-1 : ℝ)..1, D t * star (deriv φ₀ t) = 0 := by
      have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
          D t * star (deriv φ₀ t) = D t * star ((w_d2.1 : BeamL2) t) := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [MemLp.coeFn_toLp hφ₀.isInH1Interval.memLp_deriv] with t ht
        change D t * star (deriv φ₀ t) =
          D t * star ((MemLp.toLp (deriv φ₀) hφ₀.isInH1Interval.memLp_deriv : BeamL2) t)
        rw [ht]
      rw [intervalIntegral.integral_congr_ae hae, hDw]
    have hφ₀_deriv_ae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
        deriv φ₀ t = ψ t - mψ - αψ * deriv η t := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hdφ_ioo : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (-1) 1)), HasDerivAt φ (deriv φ t) t :=
        (ae_restrict_iff' measurableSet_Ioo).mpr
          ((hφ.isInH1Interval.ae_hasDerivAt (by norm_num)).mono fun t ht hmem ↦
            ht (by rw [uIoc_of_le (by norm_num)]; exact Ioo_subset_Ioc_self hmem))
      have hdη_ioo : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (-1) 1)), HasDerivAt η (deriv η t) t :=
        (ae_restrict_iff' measurableSet_Ioo).mpr
          ((hη.isInH1Interval.ae_hasDerivAt (by norm_num)).mono fun t ht hmem ↦
            ht (by rw [uIoc_of_le (by norm_num)]; exact Ioo_subset_Ioc_self hmem))
      filter_upwards [deriv_primitive_beamL2_ae_eq ψ₀_l2, hψ₀_ae, hdφ_ioo, hdη_ioo] with
        t hd1 hψ0 hdφ hdη
      have hdφ₀ : HasDerivAt φ₀ (deriv φ t - αψ * deriv η t) t :=
        hdφ.sub (hdη.const_mul αψ)
      rw [hdφ₀.deriv]
      change deriv (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (ψ₀_l2 : ℝ → ℂ) s) t - αψ * deriv η t =
        ψ t - mψ - αψ * deriv η t
      rw [hd1, hψ0]
    have hsplit1 : ∫ t in (-1 : ℝ)..1, D t * star (ψ t - mψ) = star αψ * Cη := by
      have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
          D t * star (deriv φ₀ t) =
            D t * star (ψ t - mψ) - star αψ * (D t * star (deriv η t)) := by
        filter_upwards [hφ₀_deriv_ae] with t ht hmem
        rw [ht hmem, star_sub, star_mul, mul_sub]; ring
      rw [intervalIntegral.integral_congr_ae hae] at hD_φ₀
      have hi_a : IntervalIntegrable (fun t : ℝ ↦ D t * star (ψ t - mψ)) volume (-1) 1 :=
        (intervalIntegrable_mul_star_beamL2 D ψ₀_l2).congr_ae (by
          rw [uIoc_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          filter_upwards [hψ₀_ae] with t ht; rw [ht])
      have hi_b : IntervalIntegrable (fun t : ℝ ↦ star αψ * (D t * star (deriv η t)))
          volume (-1) 1 :=
        (TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num)
          (TauCeti.isInL2Interval_iff.mpr (Lp.memLp D))
          (TauCeti.isInL2Interval_iff.mpr hη.isInH1Interval.memLp_deriv)).const_mul (star αψ)
      rw [intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul,
        sub_eq_zero] at hD_φ₀
      exact hD_φ₀
    have hφ_ibp : ∫ t in (-1 : ℝ)..1, φ t = -∫ t in (-1 : ℝ)..1, (t : ℂ) * ψ t := by
      have hcoord_h1 : TauCeti.IsInH1Interval (-1) 1 (fun t : ℝ ↦ (t : ℂ)) :=
        TauCeti.isInH1Interval_of_contDiff
          (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t))
      have hibp := TauCeti.integral_deriv_mul_star_eq_sub (a := (-1 : ℝ)) (b := 1)
        (by norm_num) hφ.isInH1Interval hcoord_h1
      have hφ_ends := (TauCeti.isInH1ZeroInterval_iff.mp hφ).2
      rw [hφ_ends.1, hφ_ends.2] at hibp
      simp only [zero_mul, sub_self, zero_sub] at hibp
      have hae1 : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
          deriv φ t * star ((t : ℂ)) = (t : ℂ) * (ψ t - mψ) := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [deriv_primitive_beamL2_ae_eq ψ₀_l2, hψ₀_ae] with t hd1 hψ0
        change deriv (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (ψ₀_l2 : ℝ → ℂ) s) t * star ((t : ℂ)) =
          (t : ℂ) * (ψ t - mψ)
        rw [hd1, hψ0, Complex.star_def, Complex.conj_ofReal, mul_comm]
      have hae2 : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
          φ t * star (deriv (fun s : ℝ ↦ (s : ℂ)) t) = φ t := by
        refine Eventually.of_forall fun t _ ↦ ?_
        have hd : deriv (fun s : ℝ ↦ (s : ℂ)) t = 1 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).deriv
        rw [hd, star_one, mul_one]
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2] at hibp
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * ψ t) volume (-1) 1 :=
        ((TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num)
          (TauCeti.isInL2Interval_iff.mpr memLp_coord_beamMeasure)
          hψ.isInH1Interval.isInL2Interval.star).congr_ae
            (Eventually.of_forall fun t ↦ by simp))
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * mψ) volume (-1) 1 :=
        ((TauCeti.isInL2Interval_iff.mpr memLp_coord_beamMeasure).intervalIntegrable
          (by norm_num)).mul_const mψ
      have hsub_t : ∫ t in (-1 : ℝ)..1, (t : ℂ) * (ψ t - mψ) =
          ∫ t in (-1 : ℝ)..1, (t : ℂ) * ψ t := by
        simp only [mul_sub]
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const]
        have hcoord0 : ∫ t in (-1 : ℝ)..1, (t : ℂ) = 0 := by
          have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
            (intervalIntegrable_id (μ := volume) (a := (-1 : ℝ)) (b := 1))
          simp only [Complex.ofRealCLM_apply] at hcomm
          rw [hcomm]; simp
        rw [hcoord0, zero_mul, sub_zero]
      rw [hsub_t] at hibp
      rw [hibp, neg_neg]
    have hα_Cη : star αψ * Cη = ∫ t in (-1 : ℝ)..1, (c₂ * (t : ℂ)) * star (ψ t) := by
      have hconj : star (∫ t in (-1 : ℝ)..1, (t : ℂ) * ψ t) =
          ∫ t in (-1 : ℝ)..1, (t : ℂ) * star (ψ t) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        have hc : ∫ x in Ioc (-1 : ℝ) 1, star ((x : ℂ) * ψ x) =
            star (∫ x in Ioc (-1 : ℝ) 1, (x : ℂ) * ψ x) := by
          simp_rw [Complex.star_def]; exact integral_conj
        rw [← hc]
        congr 1; funext t
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hαψ_eq : αψ = (∫ t in (-1 : ℝ)..1, φ t) / Iη := rfl
      have hc2_eq : c₂ = -(Cη / star Iη) := rfl
      simp_rw [mul_assoc]
      rw [hαψ_eq, hφ_ibp, star_div₀, star_neg, neg_div, neg_mul, hconj, hc2_eq,
        intervalIntegral.integral_const_mul]
      ring
    have hc1_term : ∫ t in (-1 : ℝ)..1, D t * star mψ =
        ∫ t in (-1 : ℝ)..1, c₁ * star (ψ t) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      have hconj : star (∫ t in (-1 : ℝ)..1, ψ t) = ∫ t in (-1 : ℝ)..1, star (ψ t) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        have hc : ∫ x in Ioc (-1 : ℝ) 1, star (ψ x) = star (∫ x in Ioc (-1 : ℝ) 1, ψ x) := by
          simp_rw [Complex.star_def]; exact integral_conj
        exact hc.symm
      dsimp only [mψ, c₁]
      rw [star_mul, hconj]
      have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
        rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
      rw [hhalf]; ring
    have hae_F : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
        F_l2 t * star (ψ t) =
          D t * star (ψ t - mψ) + D t * star mψ - c₁ * star (ψ t) -
            (c₂ * (t : ℂ)) * star (ψ t) := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [hF_ae] with t ht
      rw [ht, star_sub]; ring
    rw [intervalIntegral.integral_congr_ae hae_F]
    have hi_1 : IntervalIntegrable (fun t : ℝ ↦ D t * star (ψ t - mψ)) volume (-1) 1 :=
      (intervalIntegrable_mul_star_beamL2 D ψ₀_l2).congr_ae (by
        rw [uIoc_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [hψ₀_ae] with t ht
        rw [ht])
    have hi_2 : IntervalIntegrable (fun t : ℝ ↦ D t * star mψ) volume (-1) 1 :=
      (intervalIntegrable_beamL2 D).mul_const _
    have hi_3 : IntervalIntegrable (fun t : ℝ ↦ c₁ * star (ψ t)) volume (-1) 1 :=
      (hψ.isInH1Interval.isInL2Interval.star.intervalIntegrable (by norm_num)).const_mul c₁
    have hi_4 : IntervalIntegrable (fun t : ℝ ↦ (c₂ * (t : ℂ)) * star (ψ t)) volume (-1) 1 := by
      refine ((TauCeti.intervalIntegrable_mul_star_of_isInL2Interval (by norm_num)
        (TauCeti.isInL2Interval_iff.mpr memLp_coord_beamMeasure)
        hψ.isInH1Interval.isInL2Interval).const_mul c₂).congr_ae ?_
      exact Eventually.of_forall fun t ↦ by ring
    have hi_12 :
        IntervalIntegrable (fun t : ℝ ↦ D t * star (ψ t - mψ) + D t * star mψ) volume (-1) 1 :=
      hi_1.add hi_2
    rw [intervalIntegral.integral_sub (hi_12.sub hi_3) hi_4,
      intervalIntegral.integral_sub hi_12 hi_3,
      intervalIntegral.integral_add hi_1 hi_2, hsplit1, hα_Cη, hc1_term]
    ring
  let F₁ : ℝ → ℂ := fun x ↦ ∫ t in (-1 : ℝ)..x, (F_l2 : ℝ → ℂ) t
  have hF₁_h1 : TauCeti.IsInH1Interval (-1) 1 F₁ := isInH1Interval_primitive_beamL2 F_l2
  have hF₁_zero : TauCeti.IsInH1ZeroInterval (-1) 1 F₁ :=
    TauCeti.isInH1ZeroInterval_iff.mpr ⟨hF₁_h1, intervalIntegral.integral_same, hF_int_zero⟩
  set mF₁ : ℂ := (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, F₁ t
  have hF₁_memLp : MemLp F₁ 2 beamMeasure := TauCeti.isInL2Interval_iff.mp hF₁_h1.isInL2Interval
  let ψF_l2 : BeamL2 := MemLp.toLp F₁ hF₁_memLp - mF₁ • beamConstOneL2
  have hψF_ae : (ψF_l2 : ℝ → ℂ) =ᵐ[beamMeasure] fun t ↦ F₁ t - mF₁ := by
    filter_upwards [Lp.coeFn_sub (MemLp.toLp F₁ hF₁_memLp) (mF₁ • beamConstOneL2),
      MemLp.coeFn_toLp hF₁_memLp, Lp.coeFn_smul mF₁ beamConstOneL2,
      MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with t h1 h2 h3 h4
    change (MemLp.toLp F₁ hF₁_memLp - mF₁ • beamConstOneL2 : BeamL2) t = F₁ t - mF₁
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
    have hc1 : (beamConstOneL2 : BeamL2) t = 1 := h4
    rw [hc1, mul_one]
  let ψF : ℝ → ℂ := fun x ↦ ∫ t in (-1 : ℝ)..x, (ψF_l2 : ℝ → ℂ) t
  have hψF_zero : TauCeti.IsInH1ZeroInterval (-1) 1 ψF := by
    rw [TauCeti.isInH1ZeroInterval_iff]
    refine ⟨isInH1Interval_primitive_beamL2 ψF_l2, intervalIntegral.integral_same, ?_⟩
    dsimp only [ψF]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hψF_ae,
      MeasureTheory.integral_sub hF₁_h1.isInL2Interval.integrableOn
        (integrableOn_const (by simp))]
    have hconst : ∫ _ in Ioo (-1 : ℝ) 1, mF₁ = 2 * mF₁ := by
      simp only [MeasureTheory.integral_const, Measure.real]
      norm_num
    rw [hconst, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    dsimp only [mF₁]; ring
  have hibpF := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
    (by norm_num) hF₁_h1 hψF_zero
  have horthF := hF_orth ψF hψF_zero
  have hF₁_deriv_eq : ∫ t in (-1 : ℝ)..1, deriv F₁ t * star (ψF t) = 0 := by
    have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
        deriv F₁ t * star (ψF t) = F_l2 t * star (ψF t) := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [deriv_primitive_beamL2_ae_eq F_l2] with t ht
      change deriv (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (F_l2 : ℝ → ℂ) s) t * star (ψF t) =
        F_l2 t * star (ψF t)
      rw [ht]
    rw [intervalIntegral.integral_congr_ae hae, horthF]
  rw [hF₁_deriv_eq, zero_eq_neg] at hibpF
  have hnorm_sq_zero : ∫ t in (-1 : ℝ)..1, ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
        F₁ t * star (deriv ψF t) =
          ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ) + mF₁ * star (F₁ t - mF₁) := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [deriv_primitive_beamL2_ae_eq ψF_l2, hψF_ae] with t hd1 hψf
      change F₁ t * star (deriv (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, (ψF_l2 : ℝ → ℂ) s) t) =
        ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ) + mF₁ * star (F₁ t - mF₁)
      rw [hd1, hψf]
      calc F₁ t * star (F₁ t - mF₁)
          = (F₁ t - mF₁) * star (F₁ t - mF₁) + mF₁ * star (F₁ t - mF₁) := by ring
        _ = ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ) + mF₁ * star (F₁ t - mF₁) := by
            rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [intervalIntegral.integral_congr_ae hae] at hibpF
    have hcont_norm : ContinuousOn (fun t : ℝ ↦ ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ)) (Icc (-1) 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((hF₁_h1.continuousOn.sub continuousOn_const).norm.pow 2)
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ)) volume (-1) 1 :=
      (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hcont_norm).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ mF₁ * star (F₁ t - mF₁)) volume (-1) 1 :=
      ((hF₁_h1.isInL2Interval.sub (TauCeti.isInL2Interval_of_continuousOn
        continuousOn_const)).star.intervalIntegrable (by norm_num)).const_mul mF₁
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hibpF
    have hmean0 : ∫ t in (-1 : ℝ)..1, star (F₁ t - mF₁) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hconj : ∫ x in Ioc (-1 : ℝ) 1, star (F₁ x - mF₁) =
          star (∫ x in Ioc (-1 : ℝ) 1, (F₁ x - mF₁)) := by
        simp_rw [Complex.star_def]
        exact integral_conj
      have hsub_int : ∫ x in Ioc (-1 : ℝ) 1, (F₁ x - mF₁) = 0 := by
        rw [integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_sub hF₁_h1.isInL2Interval.integrableOn
            (integrableOn_const (by simp))]
        have hconst : ∫ _ in Ioo (-1 : ℝ) 1, mF₁ = 2 * mF₁ := by
          simp only [MeasureTheory.integral_const, Measure.real]
          norm_num
        rw [hconst, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
        dsimp only [mF₁]; ring
      rw [hconj, hsub_int, star_zero]
    rw [hmean0, mul_zero, add_zero] at hibpF
    exact hibpF
  have hF₁_eq_m : ∀ t ∈ Icc (-1 : ℝ) 1, F₁ t = mF₁ := by
    have hreal : ∫ t in (-1 : ℝ)..1, ‖F₁ t - mF₁‖ ^ 2 = 0 := by
      have hre0 : (∫ t in (-1 : ℝ)..1, ((‖F₁ t - mF₁‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
        rw [hnorm_sq_zero, Complex.zero_re]
      rw [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre0
      exact hre0
    have hcont_sq : ContinuousOn (fun t : ℝ ↦ ‖F₁ t - mF₁‖ ^ 2) (Icc (-1) 1) :=
      (hF₁_h1.continuousOn.sub continuousOn_const).norm.pow 2
    intro t ht
    by_contra hne
    have ht_pos : 0 < ‖F₁ t - mF₁‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hev_pos : ∀ᶠ s in 𝓝[Icc (-1 : ℝ) 1] t, 0 < ‖F₁ s - mF₁‖ ^ 2 :=
      (hcont_sq t ht).eventually (Ioi_mem_nhds ht_pos)
    have hcl : t ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]; exact ht
    have hnonempty : (Ioo (-1 : ℝ) 1 ∩ {s | 0 < ‖F₁ s - mF₁‖ ^ 2}).Nonempty := by
      rw [mem_closure_iff_nhdsWithin_neBot] at hcl
      have hev_ioo : ∀ᶠ s in 𝓝[Ioo (-1 : ℝ) 1] t, 0 < ‖F₁ s - mF₁‖ ^ 2 :=
        nhdsWithin_mono t Ioo_subset_Icc_self hev_pos
      obtain ⟨y, hy_pos, hy_ioo⟩ := (hev_ioo.and self_mem_nhdsWithin).exists
      exact ⟨y, hy_ioo, hy_pos⟩
    obtain ⟨y, hy_ioo, hy_pos⟩ := hnonempty
    have hpos := intervalIntegral.integral_pos (by norm_num) hcont_sq (fun _ _ ↦ sq_nonneg _)
      ⟨y, Ioo_subset_Icc_self hy_ioo, hy_pos⟩
    linarith
  have hmF₁_zero : mF₁ = 0 := by
    have h := hF₁_eq_m (-1) ⟨le_rfl, by norm_num⟩
    have h0 : F₁ (-1) = 0 := intervalIntegral.integral_same
    rw [h0] at h; exact h.symm
  have hF₁_ident_zero : ∀ t ∈ Icc (-1 : ℝ) 1, F₁ t = 0 := fun t ht ↦ by
    rw [hF₁_eq_m t ht, hmF₁_zero]
  have hF_ae_zero : (F_l2 : ℝ → ℂ) =ᵐ[beamMeasure] 0 := by
    have hderiv0 : deriv F₁ =ᵐ[beamMeasure] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hev : F₁ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦
        hF₁_ident_zero s hs
      rw [hev.deriv_eq]; simp
    exact (deriv_primitive_beamL2_ae_eq F_l2).symm.trans hderiv0
  refine ⟨fun x ↦ G₂ x + c₁ + c₂ * (x : ℂ), fun x ↦ G₁ x + c₂, ⟨fun x hx ↦ ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [hpG.1 x hx, intervalIntegral.integral_add
      ((hG₁.isInL2Interval.intervalIntegrable (by norm_num)).mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right hx.2))
      intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul]
    simp only [G₂, intervalIntegral.integral_same, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring
  · exact hG₁.add (TauCeti.isInH1Interval_of_contDiff contDiff_const)
  · filter_upwards [hD_ae, hF_ae, hF_ae_zero] with x hD hF h0
    rw [Pi.zero_apply] at h0
    linear_combination -h0 + hF + hD
  · have hae_d : deriv (fun x : ℝ ↦ G₁ x + c₂) =ᵐ[beamMeasure] deriv G₁ := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x _ ↦ ?_
      change deriv (fun y ↦ G₁ y + c₂) x = deriv G₁ x
      exact deriv_add_const c₂
    exact hae_d.trans hG₁_deriv

end Regularity

/-! ### Canonical `Sobolev.W22Complex` bridge equivalences -/

section SobolevBridge

/-- The open spatial interval `(-1, 1)` as a `TopologicalSpace.Opens ℝ`. -/
abbrev beamOpens : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

/-- Closure of the zero-trace `W^{2,2}(-1, 1; ℂ)` predicate under addition. -/
theorem beamW22Zero_add_mem
    {U V : Sobolev.W22Complex volume beamOpens}
    (hU : Sobolev.W22Complex.lowerOrder U ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 U ∈ TauCeti.w12ZeroSubmodule volume beamOpens)
    (hV : Sobolev.W22Complex.lowerOrder V ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 V ∈ TauCeti.w12ZeroSubmodule volume beamOpens) :
    Sobolev.W22Complex.lowerOrder (U + V) ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 (U + V) ∈
        TauCeti.w12ZeroSubmodule volume beamOpens := by
  refine ⟨?_, ?_⟩
  · rw [← Sobolev.W22Complex.lowerOrderL_apply, map_add, Sobolev.W22Complex.lowerOrderL_apply,
      Sobolev.W22Complex.lowerOrderL_apply]
    exact Submodule.add_mem _ hU.1 hV.1
  · rw [map_add]
    exact Submodule.add_mem _ hU.2 hV.2

/-- Closure of the zero-trace `W^{2,2}(-1, 1; ℂ)` predicate under complex scalar
multiplication. -/
theorem beamW22Zero_smul_mem (c : ℂ)
    {U : Sobolev.W22Complex volume beamOpens}
    (hU : Sobolev.W22Complex.lowerOrder U ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 U ∈ TauCeti.w12ZeroSubmodule volume beamOpens) :
    Sobolev.W22Complex.lowerOrder (c • U) ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 (c • U) ∈
        TauCeti.w12ZeroSubmodule volume beamOpens := by
  refine ⟨?_, ?_⟩
  · rw [← Sobolev.W22Complex.lowerOrderL_apply, map_smul, Sobolev.W22Complex.lowerOrderL_apply]
    exact Submodule.smul_mem _ c hU.1
  · rw [map_smul]
    exact Submodule.smul_mem _ c hU.2

/-- Zero-trace subspace
`{U ∈ W^{2,2}(-1, 1; ℂ) | U ∈ W₀^{1,2}(-1, 1; ℂ) ∧ U' ∈ W₀^{1,2}(-1, 1; ℂ)}`. -/
def beamW22ZeroSubmodule :
    Submodule ℂ (Sobolev.W22Complex volume beamOpens) where
  carrier := {U | Sobolev.W22Complex.lowerOrder U ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
    Sobolev.W22Complex.derivW12L (-1) 1 U ∈ TauCeti.w12ZeroSubmodule volume beamOpens}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, ← Sobolev.W22Complex.lowerOrderL_apply, map_zero, map_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  add_mem' hU hV := beamW22Zero_add_mem hU hV
  smul_mem' c U hU := beamW22Zero_smul_mem c hU

/-- Type of elements in `beamW22ZeroSubmodule`. -/
abbrev BeamW22ZeroSub : Type := beamW22ZeroSubmodule

private lemma w12Zero_eq_zero_of_grad_ae_eq_zero
    {w : TauCeti.W12Complex volume beamOpens}
    (hw0 : w ∈ TauCeti.w12ZeroSubmodule volume beamOpens)
    (hgrad : TauCeti.W12Complex.grad w =ᵐ[beamMeasure] 0) : w = 0 := by
  have htrace : TauCeti.W12Complex.intervalTraceL (by norm_num : (-1 : ℝ) < 1) w = 0 :=
    (TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL
      (by norm_num : (-1 : ℝ) < 1) w).mp hw0
  have hleft : TauCeti.W12Complex.intervalRepresentative (by norm_num : (-1 : ℝ) < 1) w
      ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := by
    have hfst := congrArg Prod.fst htrace
    rw [TauCeti.W12Complex.intervalTraceL_apply] at hfst
    exact hfst
  have hrep : ∀ t : Icc (-1 : ℝ) 1,
      TauCeti.W12Complex.intervalRepresentative (by norm_num : (-1 : ℝ) < 1) w t = 0 := by
    intro t
    have hftc := TauCeti.W12Complex.integral_grad_eq_intervalRepresentative_sub
      (by norm_num : (-1 : ℝ) < 1) w ⟨-1, left_mem_Icc.2 (by norm_num)⟩ t
    have hint0 : ∫ r in (-1 : ℝ)..t.1, TauCeti.W12Complex.grad w r = 0 := by
      rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        hgrad)]
      simp
    rw [hint0, hleft, sub_zero] at hftc
    exact hftc.symm
  apply TauCeti.W12Complex.ext_value
  apply Lp.ext
  have hzero : (TauCeti.W12Complex.value (0 : TauCeti.W12Complex volume beamOpens) : ℝ →
    ℂ) =ᵐ[beamMeasure]
      0 := by
    rw [← TauCeti.W12Complex.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℂ 2 beamMeasure
  refine (TauCeti.W12Complex.value_ae_eq_intervalRepresentative
    (by norm_num : (-1 : ℝ) < 1) w).trans (EventuallyEq.trans ?_ hzero.symm)
  exact Eventually.of_forall fun x ↦ hrep (projIcc (-1) 1 (by norm_num) x)

private lemma eq_of_mem_beamW22Zero_of_secondDeriv_eq
    {U V : Sobolev.W22Complex volume beamOpens}
    (hU : Sobolev.W22Complex.lowerOrder U ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 U ∈ TauCeti.w12ZeroSubmodule volume beamOpens)
    (hV : Sobolev.W22Complex.lowerOrder V ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 V ∈ TauCeti.w12ZeroSubmodule volume beamOpens)
    (hsd : (Sobolev.W22Complex.secondDeriv U : ℝ → ℂ) =ᵐ[beamMeasure]
      Sobolev.W22Complex.secondDeriv V) : U = V := by
  have hD : Sobolev.W22Complex.lowerOrder (U - V) ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
    Sobolev.W22Complex.derivW12L (-1) 1 (U - V) ∈
      TauCeti.w12ZeroSubmodule volume beamOpens := by
    rw [sub_eq_add_neg]
    refine beamW22Zero_add_mem hU ⟨?_, ?_⟩
    · rw [← Sobolev.W22Complex.lowerOrderL_apply, map_neg, Sobolev.W22Complex.lowerOrderL_apply]
      exact Submodule.neg_mem _ hV.1
    · rw [map_neg]
      exact Submodule.neg_mem _ hV.2
  have hsdD : Sobolev.W22Complex.secondDeriv (U - V) = 0 := by
    rw [← Sobolev.W22Complex.secondDerivL_apply, map_sub, Sobolev.W22Complex.secondDerivL_apply,
      Sobolev.W22Complex.secondDerivL_apply, Lp.ext hsd, sub_self]
  have hdW : Sobolev.W22Complex.derivW12L (-1) 1 (U - V) = 0 := by
    refine w12Zero_eq_zero_of_grad_ae_eq_zero hD.2 ?_
    rw [Sobolev.W22Complex.grad_derivW12L, hsdD]
    exact Lp.coeFn_zero ℂ 2 beamMeasure
  have hlo : Sobolev.W22Complex.lowerOrder (U - V) = 0 := by
    refine w12Zero_eq_zero_of_grad_ae_eq_zero hD.1 ?_
    rw [← Sobolev.W22Complex.value_derivW12L (-1) 1 (U - V), hdW, ← TauCeti.W12Complex.valueL_apply,
      map_zero]
    exact Lp.coeFn_zero ℂ 2 beamMeasure
  have hlo0 : Sobolev.W22Complex.lowerOrder (U - V) =
      Sobolev.W22Complex.lowerOrder (0 : Sobolev.W22Complex volume beamOpens) :=
    hlo.trans (by rw [← Sobolev.W22Complex.lowerOrderL_apply, map_zero])
  have hD0 : U - V = 0 := by
    apply Sobolev.W22Complex.ext
    · apply TauCeti.Wkp.ext_lowerOrder 1
      exact (Sobolev.W22Complex.re_lowerOrder (U - V)).symm.trans
        ((congrArg TauCeti.W12Complex.re hlo0).trans (Sobolev.W22Complex.re_lowerOrder 0))
    · apply TauCeti.Wkp.ext_lowerOrder 1
      exact (Sobolev.W22Complex.im_lowerOrder (U - V)).symm.trans
        ((congrArg TauCeti.W12Complex.im hlo0).trans (Sobolev.W22Complex.im_lowerOrder 0))
  exact sub_eq_zero.mp hD0

private lemma exists_beamW22Zero_secondDeriv_eq (u : BeamH2Zero) :
    ∃ U : Sobolev.W22Complex volume beamOpens,
      (Sobolev.W22Complex.lowerOrder U ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
        Sobolev.W22Complex.derivW12L (-1) 1 U ∈ TauCeti.w12ZeroSubmodule volume beamOpens) ∧
      Sobolev.W22Complex.secondDeriv U = (u.1 : BeamL2) := by
  obtain ⟨w, hw_val, hw_grad, _⟩ := TauCeti.W12Complex.exists_of_isInH1Interval
    (by norm_num : (-1 : ℝ) < 1) u.isInH1ZeroInterval_toFun.isInH1Interval
  have hw_grad_deriv : TauCeti.W12Complex.grad w =ᵐ[beamMeasure] u.derivFun := by
    refine hw_grad.trans ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ (u.hasDerivAt_toFun hx).deriv
  have hg_weak : TauCeti.HasWeakLineDerivOn volume beamOpens
      (TauCeti.W12Complex.grad w) (u.1 : BeamL2) 1 :=
    (u.isInH1ZeroInterval_derivFun.isInH1Interval.hasWeakLineDerivOn_deriv.congr_ae
      hw_grad_deriv.symm).congr_ae_deriv u.deriv_derivFun_ae_eq
  obtain ⟨U, hU_lo, hU_sd⟩ :=
    Sobolev.W22Complex.exists_of_grad_hasWeakLineDerivOn w (u.1 : BeamL2) hg_weak
  refine ⟨U, ⟨?_, ?_⟩, hU_sd⟩
  · rw [hU_lo]
    exact TauCeti.W12Complex.mem_w12ZeroSubmodule_of_exists_isInH1ZeroInterval
      (by norm_num) u.isInH1ZeroInterval_toFun hw_val
  · refine TauCeti.W12Complex.mem_w12ZeroSubmodule_of_exists_isInH1ZeroInterval
      (by norm_num) u.isInH1ZeroInterval_derivFun ?_
    rw [Sobolev.W22Complex.value_derivW12L, hU_lo]
    exact hw_grad_deriv

private lemma secondDeriv_mem_beamSecondDerivSubmodule
    {U : Sobolev.W22Complex volume beamOpens}
    (hU : Sobolev.W22Complex.lowerOrder U ∈ TauCeti.w12ZeroSubmodule volume beamOpens ∧
      Sobolev.W22Complex.derivW12L (-1) 1 U ∈ TauCeti.w12ZeroSubmodule volume beamOpens) :
    Sobolev.W22Complex.secondDeriv U ∈ beamSecondDerivSubmodule := by
  refine ⟨?_, ?_⟩
  · change Sobolev.W22Complex.secondDeriv U ∈ LinearMap.ker beamMomentZeroCLM.toLinearMap
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentZeroCLM_apply,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      ← Sobolev.W22Complex.grad_derivW12L (-1) 1 U,
      TauCeti.W12Complex.integral_grad_eq_intervalRepresentative_sub
        (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.derivW12L (-1) 1 U)
        ⟨-1, left_mem_Icc.2 (by norm_num)⟩ ⟨1, right_mem_Icc.2 (by norm_num)⟩]
    have htrace := (TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL
      (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.derivW12L (-1) 1 U)).mp hU.2
    rw [TauCeti.W12Complex.intervalTraceL_apply, Prod.mk_eq_zero] at htrace
    rw [htrace.2, htrace.1, sub_self]
  · change Sobolev.W22Complex.secondDeriv U ∈ LinearMap.ker beamMomentOneCLM.toLinearMap
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentOneCLM_apply,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    set d := Sobolev.W22Complex.derivW12L (-1) 1 U
    have hd_conj : d.conj ∈ TauCeti.w12ZeroSubmodule volume beamOpens :=
      TauCeti.W12Complex.conj_mem_w12ZeroSubmodule hU.2
    let v : ℝ → ℂ := fun t ↦ TauCeti.W12Complex.intervalRepresentative
      (by norm_num : (-1 : ℝ) < 1) d.conj (projIcc (-1) 1 (by norm_num) t)
    have hv : TauCeti.IsInH1ZeroInterval (-1) 1 v :=
      TauCeti.W12Complex.isInH1ZeroInterval_intervalRepresentative
        (by norm_num : (-1 : ℝ) < 1) hd_conj
    let w : ℝ → ℂ := fun t ↦ (t : ℂ)
    have hw : TauCeti.IsInH1Interval (-1) 1 w :=
      TauCeti.isInH1Interval_of_contDiff
        (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t))
    have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero (by norm_num : (-1 : ℝ) ≤ 1) hw hv
    have hlhs : ∫ t in (-1 : ℝ)..1, deriv w t * star (v t) = 0 := by
      have hae : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1) 1 →
          deriv w t * star (v t) =
            TauCeti.W12Complex.grad (Sobolev.W22Complex.lowerOrder U) t := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have hval := TauCeti.W12Complex.value_ae_eq_intervalRepresentative
          (by norm_num : (-1 : ℝ) < 1) d
        rw [Sobolev.W22Complex.value_derivW12L] at hval
        filter_upwards [hval] with t ht
        have hd1 : deriv w t = 1 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).deriv
        have hconj_v : star (v t) = TauCeti.W12Complex.intervalRepresentative
            (by norm_num : (-1 : ℝ) < 1) d (projIcc (-1) 1 (by norm_num) t) := by
          dsimp only [v]
          rw [TauCeti.W12Complex.intervalRepresentative_conj, star_star]
        rw [hd1, one_mul, hconj_v, ← ht]
      rw [intervalIntegral.integral_congr_ae hae,
        TauCeti.W12Complex.integral_grad_eq_intervalRepresentative_sub
          (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.lowerOrder U)
          ⟨-1, left_mem_Icc.2 (by norm_num)⟩ ⟨1, right_mem_Icc.2 (by norm_num)⟩]
      have htrace := (TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL
        (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.lowerOrder U)).mp hU.1
      rw [TauCeti.W12Complex.intervalTraceL_apply, Prod.mk_eq_zero] at htrace
      rw [htrace.2, htrace.1, sub_self]
    have hrhs : ∫ t in (-1 : ℝ)..1, w t * star (deriv v t) =
        ∫ t in (-1 : ℝ)..1, (t : ℂ) * Sobolev.W22Complex.secondDeriv U t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hdv := TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative
        (by norm_num : (-1 : ℝ) < 1) d.conj
      have hgc := TauCeti.W12Complex.grad_conj_ae d
      filter_upwards [hdv, hgc] with t ht1 ht2
      have hdv_eq : deriv v t = star (TauCeti.W12Complex.grad d t) :=
        ht1.symm.trans ht2
      dsimp only [w]
      rw [hdv_eq, star_star, ← Sobolev.W22Complex.grad_derivW12L (-1) 1 U]
    rw [hlhs, hrhs, zero_eq_neg] at hibp
    exact hibp

private def beamW22ZeroChoose (u : BeamH2Zero) : BeamW22ZeroSub :=
  ⟨Classical.choose (exists_beamW22Zero_secondDeriv_eq u),
    (Classical.choose_spec (exists_beamW22Zero_secondDeriv_eq u)).1⟩

private lemma beamW22ZeroChoose_secondDeriv_ae (u : BeamH2Zero) :
    (Sobolev.W22Complex.secondDeriv (beamW22ZeroChoose u).1 : ℝ → ℂ) =ᵐ[beamMeasure]
      (u.1 : ℝ → ℂ) := by
  dsimp only [beamW22ZeroChoose]
  rw [(Classical.choose_spec (exists_beamW22Zero_secondDeriv_eq u)).2]

/-- Canonical linear equivalence between `BeamH2Zero` (`H₀²(-1, 1; ℂ)`) and the zero-trace
subspace `{U ∈ W^{2,2}(-1, 1; ℂ) | U ∈ W₀^{1,2}(-1, 1; ℂ) ∧ U' ∈ W₀^{1,2}(-1, 1; ℂ)}`
of `Sobolev.W22Complex`. -/
def beamH2ZeroEquivW22Zero :
    BeamH2Zero ≃ₗ[ℂ] BeamW22ZeroSub where
  toFun := beamW22ZeroChoose
  invFun U :=
    ⟨Sobolev.W22Complex.secondDeriv U.1, secondDeriv_mem_beamSecondDerivSubmodule U.2⟩
  left_inv u := by
    apply Subtype.ext
    apply Lp.ext
    exact beamW22ZeroChoose_secondDeriv_ae u
  right_inv U := by
    apply Subtype.ext
    refine eq_of_mem_beamW22Zero_of_secondDeriv_eq (beamW22ZeroChoose _).2 U.2 ?_
    exact beamW22ZeroChoose_secondDeriv_ae _
  map_add' u v := by
    apply Subtype.ext
    refine eq_of_mem_beamW22Zero_of_secondDeriv_eq (beamW22ZeroChoose (u + v)).2
      (beamW22ZeroChoose u + beamW22ZeroChoose v).2 ?_
    have hval : (beamW22ZeroChoose u + beamW22ZeroChoose v).1 =
        (beamW22ZeroChoose u).1 + (beamW22ZeroChoose v).1 := rfl
    conv_rhs =>
      rw [hval, ← Sobolev.W22Complex.secondDerivL_apply, map_add,
        Sobolev.W22Complex.secondDerivL_apply, Sobolev.W22Complex.secondDerivL_apply]
    refine (beamW22ZeroChoose_secondDeriv_ae (u + v)).trans ?_
    filter_upwards [Lp.coeFn_add u.1 v.1,
      Lp.coeFn_add (Sobolev.W22Complex.secondDeriv (beamW22ZeroChoose u).1)
        (Sobolev.W22Complex.secondDeriv (beamW22ZeroChoose v).1),
      beamW22ZeroChoose_secondDeriv_ae u, beamW22ZeroChoose_secondDeriv_ae v] with x h1 h2 h3 h4
    change ((u.1 + v.1 : BeamL2) x) = _
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  map_smul' c u := by
    rw [RingHom.id_apply]
    apply Subtype.ext
    refine eq_of_mem_beamW22Zero_of_secondDeriv_eq (beamW22ZeroChoose (c • u)).2
      (c • beamW22ZeroChoose u).2 ?_
    have hval : (c • beamW22ZeroChoose u).1 = c • (beamW22ZeroChoose u).1 := rfl
    conv_rhs =>
      rw [hval, ← Sobolev.W22Complex.secondDerivL_apply, map_smul,
        Sobolev.W22Complex.secondDerivL_apply]
    refine (beamW22ZeroChoose_secondDeriv_ae (c • u)).trans ?_
    filter_upwards [Lp.coeFn_smul c u.1,
      Lp.coeFn_smul c (Sobolev.W22Complex.secondDeriv (beamW22ZeroChoose u).1),
      beamW22ZeroChoose_secondDeriv_ae u] with x h1 h2 h3
    change ((c • u.1 : BeamL2) x) = _
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

/-- The second weak derivative of `beamH2ZeroEquivW22Zero u` agrees a.e. with `(u.1 : ℝ → ℂ)`. -/
theorem beamH2ZeroEquivW22Zero_secondDeriv (u : BeamH2Zero) :
    (Sobolev.W22Complex.secondDeriv (beamH2ZeroEquivW22Zero u).1 : ℝ → ℂ) =ᵐ[beamMeasure]
      (u.1 : ℝ → ℂ) :=
  beamW22ZeroChoose_secondDeriv_ae u

/-- Characterization of `IsInBeamH2 M` (`M ∈ H²(-1, 1; ℂ)`) via the canonical Sobolev space
`Sobolev.W22Complex volume beamOpens` and its continuous representative on `[-1, 1]`. -/
theorem isInBeamH2_iff_exists_w22Complex (M : ℝ → ℂ) :
    IsInBeamH2 M ↔
      ContinuousOn M (Icc (-1 : ℝ) 1) ∧
        ∃ U : Sobolev.W22Complex volume beamOpens,
          ∀ t : Icc (-1 : ℝ) 1,
            M t = TauCeti.W12Complex.intervalRepresentative
              (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.lowerOrder U) t := by
  constructor
  · rintro ⟨M', hp⟩
    refine ⟨hp.isInH1Interval.continuousOn, ?_⟩
    obtain ⟨w, _, hw_grad, hw_rep⟩ := TauCeti.W12Complex.exists_of_isInH1Interval
      (by norm_num : (-1 : ℝ) < 1) hp.isInH1Interval
    have hw_grad_M' : TauCeti.W12Complex.grad w =ᵐ[beamMeasure] M' := by
      refine hw_grad.trans ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ hp.deriv_eq_on_Ioo hx
    let g : BeamL2 := hp.2.memLp_deriv.toLp (deriv M')
    have hg_ae : (g : ℝ → ℂ) =ᵐ[beamMeasure] deriv M' := MemLp.coeFn_toLp hp.2.memLp_deriv
    have hg_weak : TauCeti.HasWeakLineDerivOn volume beamOpens
        (TauCeti.W12Complex.grad w) (g : ℝ → ℂ) 1 :=
      (hp.2.hasWeakLineDerivOn_deriv.congr_ae hw_grad_M'.symm).congr_ae_deriv hg_ae.symm
    obtain ⟨U, hU_lo, _⟩ :=
      Sobolev.W22Complex.exists_of_grad_hasWeakLineDerivOn w g hg_weak
    refine ⟨U, fun t ↦ ?_⟩
    rw [hU_lo, hw_rep t]
  · rintro ⟨_, U, hrep⟩
    let M' : ℝ → ℂ := fun t ↦ Sobolev.W22Complex.derivIntervalRepresentative
      (by norm_num : (-1 : ℝ) < 1) U (projIcc (-1) 1 (by norm_num) t)
    refine ⟨M', fun x hx ↦ ?_, ?_⟩
    · have hftc := TauCeti.W12Complex.integral_grad_eq_intervalRepresentative_sub
        (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.lowerOrder U)
        ⟨-1, left_mem_Icc.2 (by norm_num)⟩ ⟨x, hx⟩
      have hae_grad := Sobolev.W22Complex.grad_lowerOrder_ae_eq_derivIntervalRepresentative
        (by norm_num : (-1 : ℝ) < 1) U
      have hint_eq : ∫ s in (-1 : ℝ)..x,
        TauCeti.W12Complex.grad (Sobolev.W22Complex.lowerOrder U) s =
          ∫ s in (-1 : ℝ)..x, M' s := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hae_grad)
      rw [hint_eq, ← hrep ⟨x, hx⟩, ← hrep ⟨-1, left_mem_Icc.2 (by norm_num)⟩] at hftc
      linear_combination -hftc
    · exact TauCeti.W12Complex.isInH1Interval_intervalRepresentative
        (by norm_num : (-1 : ℝ) < 1) (Sobolev.W22Complex.derivW12L (-1) 1 U)

end SobolevBridge

end Papers.arxiv_2111_06431
