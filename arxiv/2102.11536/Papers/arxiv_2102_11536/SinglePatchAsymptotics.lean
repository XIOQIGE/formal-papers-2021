module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2102_11536.Defs
public import Papers.arxiv_2102_11536.SinglePatchPreconditioner

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Asymptotic Exactness and B-Spline Witness for the Single-Patch Mass Preconditioner

This module establishes:
1. Mesh-size and quasi-uniformity identities (`α = 1`) for clamped uniform B-spline knot sequences
   (`clampedUniformKnot_univariateMeshSize`, `clampedUniformKnot_isQuasiUniformKnot`,
   `clampedUniformKnot_isQuasiUniformMultivariateKnot`).
2. End-to-end $h \to 0^+$ asymptotic exactness
   $\lim_{h \to 0^+} \kappa(\boldsymbol{\mathcal{M}}(h)^{-1/2} \mathbf{M}(h)
   \boldsymbol{\mathcal{M}}(h)^{-1/2}) = 1$ (`Explicitrev4.tex`, Section 5.4, Eq. (49))
   from local Jacobian determinant oscillation
   (`tendsto_singlePatchPrecond_cond_one_of_jacDet_oscillation`) and directly from
   `SinglePatchGeometry.IsRegular` via uniform continuity on `[0, 1]^d`
   (`tendsto_singlePatchPrecond_cond_one_of_regular_geometry`).
3. Fixed-mesh (`n = 1`, `p = 0` on $G(x) = 2x$, `exists_singlePatchPrecond_bspline_witness`) and
   mesh-varying (`n(h) = ⌈1/h⌉`, `p = 0` on $G(\xi) = \xi + \frac{1}{2}\xi^2$ with non-constant
   $\det(DG(\xi)) = 1 + \xi$, `exists_tendsto_singlePatchPrecond_bspline_witness`) witnesses.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_11536

open scoped Matrix
open MeasureTheory Filter Topology

private lemma posDef_physicalMass_of_jacDet_oscillation {d : ℕ} {ι : Type*} [Finite ι]
    [Nonempty ι] {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ} {j_ref : ι → ℝ}
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hj : ∀ i, 0 < j_ref i)
    (hosc : ∀ i, ∀ x ∈ parametricUnitCube d, B_hat i x ≠ 0 →
      (1 - η) * j_ref i ≤ |jacDet x| ∧ |jacDet x| ≤ (1 + η) * j_ref i)
    (hM_hat : (parametricMass B_hat).PosDef)
    (hint0 : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x) (parametricUnitCube d))
    (hintJ : ∀ i j, IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet x|)
      (parametricUnitCube d)) :
    (physicalMass B_hat jacDet).PosDef := by
  classical
  let := Fintype.ofFinite ι
  let j_min : ℝ := Finset.univ.inf' Finset.univ_nonempty j_ref
  let j_max : ℝ := Finset.univ.sup' Finset.univ_nonempty j_ref
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty j_ref
  have hj_min_pos : 0 < j_min := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty j_ref; rw [hi_min]; exact hj i_min
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  let δ : ℝ := (1 - η) * j_min
  let M_max : ℝ := (1 + η) * j_max
  have hδ : 0 < δ := mul_pos h1m hj_min_pos
  let jacDet' : (Fin d → ℝ) → ℝ := fun x ↦ if ∃ i, B_hat i x ≠ 0 then jacDet x else δ
  have hmeas : MeasurableSet (parametricUnitCube d) :=
    parametricUnitCube_def d ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h_eq_mass : physicalMass B_hat jacDet = physicalMass B_hat jacDet' := by
    ext i j; simp only [physicalMass_apply]
    refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
    dsimp only [jacDet']; split_ifs with hEx
    · rfl
    · push Not at hEx; simp only [hEx i, zero_mul]
  have hintJ' : ∀ i j,
      IntegrableOn (fun x ↦ B_hat i x * B_hat j x * |jacDet' x|) (parametricUnitCube d) := by
    intro i j; refine (hintJ i j).congr_fun (fun x _ ↦ ?_) hmeas
    dsimp only [jacDet']; split_ifs with hEx
    · rfl
    · push Not at hEx; simp only [hEx i, zero_mul]
  have hreg' : ∀ x ∈ parametricUnitCube d, δ ≤ |jacDet' x| ∧ |jacDet' x| ≤ M_max := by
    intro x hx; dsimp only [jacDet']; split_ifs with hEx
    · obtain ⟨i, hi⟩ := hEx
      exact ⟨(mul_le_mul_of_nonneg_left (Finset.inf'_le j_ref (Finset.mem_univ i)) h1m.le).trans
          (hosc i x hx hi).1,
        (hosc i x hx hi).2.trans
          (mul_le_mul_of_nonneg_left (Finset.le_sup' j_ref (Finset.mem_univ i)) h1p.le)⟩
    · rw [abs_of_pos hδ]; obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hj_lohi : j_min ≤ j_max :=
        (Finset.inf'_le j_ref (Finset.mem_univ i₀)).trans
          (Finset.le_sup' j_ref (Finset.mem_univ i₀))
      exact ⟨le_rfl, mul_le_mul (by linarith) hj_lohi hj_min_pos.le h1p.le⟩
  rw [h_eq_mass]
  exact posDef_physicalMass hM_hat hδ hreg' hint0 hintJ'

private lemma eta_nonneg_of_oscillation {d : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    {B_hat : ι → (Fin d → ℝ) → ℝ} {jacDet : (Fin d → ℝ) → ℝ} {j_ref : ι → ℝ} {η : ℝ}
    (hj : ∀ i, 0 < j_ref i)
    (hosc : ∀ i, ∀ x ∈ parametricUnitCube d, B_hat i x ≠ 0 →
      (1 - η) * j_ref i ≤ |jacDet x| ∧ |jacDet x| ≤ (1 + η) * j_ref i)
    (hM_hat : (parametricMass B_hat).PosDef) : 0 ≤ η := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpos := hM_hat.dotProduct_mulVec_pos (x := Pi.single i₀ (1 : ℝ))
    (fun h0 ↦ by have := congrFun h0 i₀; simp at this)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one,
    parametricMass_apply] at hpos
  have hEx : ∃ x ∈ parametricUnitCube d, B_hat i₀ x ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hzero : ∫ x in parametricUnitCube d, B_hat i₀ x * B_hat i₀ x =
        ∫ _ in parametricUnitCube d, (0 : ℝ) :=
      setIntegral_congr_fun
        (parametricUnitCube_def d ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        (fun x hx ↦ by simp [hnot x hx])
    rw [hzero, integral_zero] at hpos; linarith
  obtain ⟨x, hx, hne⟩ := hEx
  have hle : (1 - η) * j_ref i₀ ≤ (1 + η) * j_ref i₀ :=
    (hosc i₀ x hx hne).1.trans (hosc i₀ x hx hne).2
  linarith [le_of_mul_le_mul_right hle (hj i₀)]

/-- **End-to-end asymptotic exactness** (`Explicitrev4.tex`, Section 5.4, Eq. (49)):
for any mesh-dependent family of finite B-spline index sets `ι h` and basis functions `B_hat h`,
if the local Jacobian determinant oscillation `η h` satisfies `η h → 0` as `h → 0+` while the
parametric Riesz lower bound `μ_min > 0` and $L^1$-to-$L^2$ constant `C_int > 0` remain uniform,
then $\lim_{h \to 0^+} \kappa(\boldsymbol{\mathcal{M}}(h)^{-1/2} \mathbf{M}(h)
\boldsymbol{\mathcal{M}}(h)^{-1/2}) = 1$. -/
theorem tendsto_singlePatchPrecond_cond_one_of_jacDet_oscillation {d : ℕ}
    (ι : ℝ → Type*) [∀ h, Fintype (ι h)] [∀ h, DecidableEq (ι h)] [∀ h, Nonempty (ι h)]
    (B_hat : ∀ h : ℝ, ι h → (Fin d → ℝ) → ℝ) (jacDet : (Fin d → ℝ) → ℝ)
    (j_ref : ∀ h : ℝ, ι h → ℝ) (η : ℝ → ℝ) {μ_min C_int : ℝ}
    (hμ : 0 < μ_min) (hC : 0 < C_int)
    (hη_lim : Tendsto η (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hj : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i : ι h, 0 < j_ref h i)
    (hB_nonneg : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (i : ι h) (x : Fin d → ℝ), 0 ≤ B_hat h i x)
    (hB_sum : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ x ∈ parametricUnitCube d, ∑ i : ι h, B_hat h i x ≤ 1)
    (hosc : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h, ∀ x ∈ parametricUnitCube d, B_hat h i x ≠ 0 →
        (1 - η h) * j_ref h i ≤ |jacDet x| ∧ |jacDet x| ≤ (1 + η h) * j_ref h i)
    (hriesz : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ u : ι h → ℝ,
        μ_min * ∑ i : ι h, u i ^ 2 * parametricMass (B_hat h) i i ≤
          dotProduct u (parametricMass (B_hat h) *ᵥ u))
    (hint_le : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h,
        ∫ x in parametricUnitCube d, B_hat h i x ≤ C_int * parametricMass (B_hat h) i i)
    (hM_hat : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (parametricMass (B_hat h)).PosDef)
    (hint0 : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i j : ι h, IntegrableOn (fun x ↦ B_hat h i x * B_hat h j x) (parametricUnitCube d))
    (hint1 : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h, IntegrableOn (fun x ↦ B_hat h i x) (parametricUnitCube d))
    (hintJ : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i j : ι h,
        IntegrableOn (fun x ↦ B_hat h i x * B_hat h j x * |jacDet x|) (parametricUnitCube d)) :
    Tendsto
      (fun h : ℝ ↦
        let M_hat := parametricMass (B_hat h)
        let M := physicalMass (B_hat h) jacDet
        let M_cal := singlePatchPrecond M_hat M
        @dite ℝ ((singlePatchPreconditionedMass M_cal M).PosDef)
          (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let α : ℝ → ℝ := fun t ↦ Real.sqrt (C_int / μ_min) * (Real.sqrt ((1 + t) / (1 - t)) - 1)
  let eps : ℝ → ℝ := fun t ↦ 2 * α t + α t ^ 2
  have h_alpha_tendsto : Tendsto (fun h ↦ α (η h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hq : Tendsto (fun t : ℝ ↦ (1 + t) / (1 - t)) (nhds 0)
        (nhds ((1 + (0 : ℝ)) / (1 - 0))) :=
      ((continuous_const.add continuous_id).tendsto 0).div
        ((continuous_const.sub continuous_id).tendsto 0) (by norm_num)
    norm_num at hq
    have hs : Tendsto (fun t : ℝ ↦ Real.sqrt ((1 + t) / (1 - t))) (nhds 0)
        (nhds (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hq
    rw [Real.sqrt_one] at hs
    have ha : Tendsto α (nhds 0) (nhds (Real.sqrt (C_int / μ_min) * (1 - 1))) :=
      tendsto_const_nhds.mul (hs.sub tendsto_const_nhds)
    rw [sub_self, mul_zero] at ha; exact ha.comp hη_lim
  have h_eps_tendsto : Tendsto (fun h ↦ eps (η h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have he : Tendsto (fun h ↦ 2 * α (η h) + α (η h) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (0 : ℝ) + (0 : ℝ) ^ 2)) :=
      (tendsto_const_nhds.mul h_alpha_tendsto).add (h_alpha_tendsto.pow 2)
    norm_num at he; exact he
  have h_ev : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∃ hPrec : (singlePatchPreconditionedMass
          (singlePatchPrecond (parametricMass (B_hat h)) (physicalMass (B_hat h) jacDet))
          (physicalMass (B_hat h) jacDet)).PosDef,
        hPrec.spectralCond ≤ (1 + eps (η h)) / (1 - eps (η h)) := by
    filter_upwards [hη_lim (Iio_mem_nhds zero_lt_one), h_eps_tendsto (Iio_mem_nhds zero_lt_one),
      hj, hB_nonneg, hB_sum, hosc, hriesz, hint_le, hM_hat, hint0, hint1, hintJ] with
      h hη1 heps1 hjh hBn hBs hosch hrh hilh hMh hint0h hint1h hintJh
    have hη0 : 0 ≤ η h := eta_nonneg_of_oscillation hjh hosch hMh
    have hM_pos := posDef_physicalMass_of_jacDet_oscillation hη0 hη1 hjh hosch hMh hint0h hintJh
    exact spectralCond_singlePatchPreconditionedMass_le_of_eps
      (posDef_singlePatchPrecond hMh hM_pos) hM_pos heps1
      (quadForm_sandwich_of_jacDet_oscillation hη0 hη1 hjh hμ hC hBn hBs hosch
        hrh hilh hMh hint0h hint1h hintJh)
  have h_lo : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      (1 : ℝ) ≤
        @dite ℝ ((singlePatchPreconditionedMass
            (singlePatchPrecond (parametricMass (B_hat h)) (physicalMass (B_hat h) jacDet))
            (physicalMass (B_hat h) jacDet)).PosDef)
          (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1) :=
    h_ev.mono fun h ⟨hPrec, _⟩ ↦ by simp only [hPrec, ↓reduceDIte]; exact hPrec.one_le_spectralCond
  have h_hi : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      (@dite ℝ ((singlePatchPreconditionedMass
          (singlePatchPrecond (parametricMass (B_hat h)) (physicalMass (B_hat h) jacDet))
          (physicalMass (B_hat h) jacDet)).PosDef)
        (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1)) ≤
          (1 + eps (η h)) / (1 - eps (η h)) :=
    h_ev.mono fun h ⟨hPrec, hcond⟩ ↦ by simp only [hPrec, ↓reduceDIte]; exact hcond
  have h_upper :
      Tendsto (fun h : ℝ ↦ (1 + eps (η h)) / (1 - eps (η h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlim :
        Tendsto (fun h : ℝ ↦ (1 + eps (η h)) / (1 - eps (η h)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + (0 : ℝ)) / (1 - 0))) :=
      (tendsto_const_nhds.add h_eps_tendsto).div
        (tendsto_const_nhds.sub h_eps_tendsto) (by norm_num)
    norm_num at hlim; exact hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper h_lo h_hi

/-! ### 2. Mesh Size and Quasi-Uniformity of Clamped Uniform Knot Sequences -/

private lemma clampedUniformKnot_mem_interior_formula {n p : ℕ} (hpn : p ≤ n) {j : ℕ}
    (hpj : p ≤ j) (hjn : j ≤ n + 1) :
    BSpline.clampedUniformKnot n p 0 1 j =
      ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hpj with rfl | hpj_lt
  · simp
  · rcases eq_or_lt_of_le hjn with rfl | hjn_lt
    · rw [BSpline.clampedUniformKnot_of_ge hpn 0 1 le_rfl]
      have hsub : n + 1 - p = n - p + 1 := by omega
      rw [hsub, div_self (by positivity)]
    · rw [BSpline.clampedUniformKnot_def,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      ring

private lemma clampedUniformKnot_step_eq {n p : ℕ} (hpn : p ≤ n) (i : ℕ) :
    BSpline.clampedUniformKnot n p 0 1 (i + 1) - BSpline.clampedUniformKnot n p 0 1 i =
      if p ≤ i ∧ i ≤ n then 1 / ((n - p + 1 : ℕ) : ℝ) else 0 := by
  split_ifs with hi
  · rw [clampedUniformKnot_mem_interior_formula hpn (by omega) (by omega),
      clampedUniformKnot_mem_interior_formula hpn hi.1 (by omega)]
    have hsub : i + 1 - p = (i - p) + 1 := by omega
    rw [hsub]; push_cast; ring
  · rcases lt_or_ge i p with hip | hpi
    · rw [BSpline.clampedUniformKnot_of_le n p 0 1 (by omega),
        BSpline.clampedUniformKnot_of_le n p 0 1 hip.le, sub_self]
    · rw [BSpline.clampedUniformKnot_of_ge hpn 0 1 (by omega),
        BSpline.clampedUniformKnot_of_ge hpn 0 1 (by omega), sub_self]

/-- Exact univariate mesh size $h = 1 / (n - p + 1)$ of the clamped uniform knot sequence
`BSpline.clampedUniformKnot n p 0 1` on `[0, 1]` whenever `p ≤ n`
(`Explicitrev4.tex`, Section 5.1). -/
theorem clampedUniformKnot_univariateMeshSize {n p : ℕ} (hpn : p ≤ n) :
    univariateMeshSize n p (BSpline.clampedUniformKnot n p 0 1) =
      1 / ((n - p + 1 : ℕ) : ℝ) := by
  let ξ := BSpline.clampedUniformKnot n p 0 1
  have hpos : (0 : ℝ) < 1 / ((n - p + 1 : ℕ) : ℝ) := by positivity
  rw [univariateMeshSize_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [clampedUniformKnot_step_eq hpn i.1]
    split_ifs
    · exact le_of_eq (abs_of_pos hpos)
    · simpa only [abs_zero] using hpos.le
  · let i₀ : Fin (n + p + 1) := ⟨p, by omega⟩
    have hstep : |ξ (i₀.1 + 1) - ξ i₀.1| = 1 / ((n - p + 1 : ℕ) : ℝ) := by
      rw [clampedUniformKnot_step_eq hpn i₀.1,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hpn⟩ h, abs_of_pos hpos]
    exact hstep ▸ Finset.le_sup' (fun i : Fin (n + p + 1) ↦ |ξ (i.1 + 1) - ξ i.1|)
      (Finset.mem_univ i₀)

/-- Every clamped uniform knot sequence `BSpline.clampedUniformKnot n p 0 1` (`p ≤ n`) is
quasi-uniform with constant $\alpha = 1$
(`Explicitrev4.tex`, Assumption 1). -/
theorem clampedUniformKnot_isQuasiUniformKnot {n p : ℕ} (hpn : p ≤ n) :
    IsQuasiUniformKnot n p (BSpline.clampedUniformKnot n p 0 1) 1 := by
  rw [isQuasiUniformKnot_iff, clampedUniformKnot_univariateMeshSize hpn]
  refine ⟨zero_lt_one, fun i hi ↦ ?_⟩
  rw [one_mul]
  have hstep := clampedUniformKnot_step_eq hpn i.1
  split_ifs at hstep with hpi
  · exact hstep.ge
  · linarith

/-- Every isotropic multivariate clamped uniform knot family on `[0, 1]^d` (`[NeZero d]`,
`p₀ ≤ n₀`) is quasi-uniform with constant $\alpha = 1$
(`Explicitrev4.tex`, Assumption 1). -/
theorem clampedUniformKnot_isQuasiUniformMultivariateKnot {d : ℕ} [NeZero d]
    {n₀ p₀ : ℕ} (hp₀ : p₀ ≤ n₀) :
    IsQuasiUniformMultivariateKnot (fun _ : Fin d ↦ n₀) (fun _ : Fin d ↦ p₀)
      (fun _ ↦ BSpline.clampedUniformKnot n₀ p₀ 0 1) 1 := by
  rw [isQuasiUniformMultivariateKnot_def, multivariateMeshSize_def, Finset.sup'_const]
  exact ⟨zero_lt_one, fun _ i hi ↦ (clampedUniformKnot_isQuasiUniformKnot hp₀).2 i hi⟩

/-! ### 3. Asymptotic Exactness from Single-Patch Geometry Regularity -/

private lemma tendsto_oscModulus_zero {d : ℕ} (G : SinglePatchGeometry d)
    (hdiff : ∀ ξ ∈ parametricUnitCube d, DifferentiableAt ℝ G.toFun ξ)
    {Δ : ℝ → ℝ} (hΔ_lim : Tendsto Δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto
      (fun h : ℝ ↦ sSup {r : ℝ | ∃ x ∈ parametricUnitCube d, ∃ y ∈ parametricUnitCube d,
        dist x y ≤ Δ h ∧ r = |G.jacDet x - G.jacDet y|})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hunif : UniformContinuousOn G.jacDet (parametricUnitCube d) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous
      (G.continuousOn_jacDet hdiff)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  filter_upwards [hΔ_lim (Iio_mem_nhds hρ_pos)] with h hh
  let S : Set ℝ := {r : ℝ | ∃ x ∈ parametricUnitCube d, ∃ y ∈ parametricUnitCube d,
    dist x y ≤ Δ h ∧ r = |G.jacDet x - G.jacDet y|}
  have hnonneg : 0 ≤ sSup S := Real.sSup_nonneg fun r ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hle : sSup S ≤ ε / 2 := Real.sSup_le
    (fun r ⟨x, hx, y, hy, hxy, hr⟩ ↦ hr ▸ (Real.dist_eq _ _ ▸ hρ x hx y hy (hxy.trans_lt hh)).le)
    (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Asymptotic exactness from geometry regularity** (`Explicitrev4.tex`, Section 5.4,
Assumption 3 and Eq. (49)): for any regular single-patch geometry
`G.IsRegular δ` differentiable on `[0, 1]^d` and any mesh-dependent basis family whose
parametric support diameter satisfies `dist x y ≤ Δ h` with `Δ h → 0` as `h → 0+` (under
uniform Riesz, $L^1$-to-$L^2$, and integrability hypotheses), the symmetrically preconditioned
mass matrix satisfies $\lim_{h \to 0^+} \kappa(\boldsymbol{\mathcal{M}}(h)^{-1/2} \mathbf{M}(h)
\boldsymbol{\mathcal{M}}(h)^{-1/2}) = 1$. -/
theorem tendsto_singlePatchPrecond_cond_one_of_regular_geometry {d : ℕ}
    (G : SinglePatchGeometry d) {δ : ℝ} (hreg : G.IsRegular δ)
    (hdiff : ∀ ξ ∈ parametricUnitCube d, DifferentiableAt ℝ G.toFun ξ)
    (ι : ℝ → Type*) [∀ h, Fintype (ι h)] [∀ h, DecidableEq (ι h)] [∀ h, Nonempty (ι h)]
    (B_hat : ∀ h : ℝ, ι h → (Fin d → ℝ) → ℝ) (Δ : ℝ → ℝ) {μ_min C_int : ℝ}
    (hμ : 0 < μ_min) (hC : 0 < C_int)
    (hΔ_lim : Tendsto Δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hsupp : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h, ∀ x ∈ parametricUnitCube d, ∀ y ∈ parametricUnitCube d,
        B_hat h i x ≠ 0 → B_hat h i y ≠ 0 → dist x y ≤ Δ h)
    (hB_nonneg : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (i : ι h) (x : Fin d → ℝ), 0 ≤ B_hat h i x)
    (hB_sum : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ x ∈ parametricUnitCube d, ∑ i : ι h, B_hat h i x ≤ 1)
    (hriesz : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ u : ι h → ℝ,
        μ_min * ∑ i : ι h, u i ^ 2 * parametricMass (B_hat h) i i ≤
          dotProduct u (parametricMass (B_hat h) *ᵥ u))
    (hint_le : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h,
        ∫ x in parametricUnitCube d, B_hat h i x ≤ C_int * parametricMass (B_hat h) i i)
    (hM_hat : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (parametricMass (B_hat h)).PosDef)
    (hint0 : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i j : ι h, IntegrableOn (fun x ↦ B_hat h i x * B_hat h j x) (parametricUnitCube d))
    (hint1 : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h, IntegrableOn (fun x ↦ B_hat h i x) (parametricUnitCube d))
    (hintJ : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i j : ι h,
        IntegrableOn (fun x ↦ B_hat h i x * B_hat h j x * |G.jacDet x|) (parametricUnitCube d)) :
    Tendsto
      (fun h : ℝ ↦
        let M_hat := parametricMass (B_hat h)
        let M := physicalMass (B_hat h) G.jacDet
        let M_cal := singlePatchPrecond M_hat M
        @dite ℝ ((singlePatchPreconditionedMass M_cal M).PosDef)
          (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  have hδ : 0 < δ := hreg.1
  have hjac_ge : ∀ ξ ∈ parametricUnitCube d, δ ≤ G.jacDet ξ := hreg.2
  obtain ⟨M_max, _, hM_max⟩ := G.exists_upper_bound_jacDet hdiff
  let ω : ℝ → ℝ := fun h ↦ sSup {r : ℝ | ∃ x ∈ parametricUnitCube d,
    ∃ y ∈ parametricUnitCube d, dist x y ≤ Δ h ∧ r = |G.jacDet x - G.jacDet y|}
  let η : ℝ → ℝ := fun h ↦ ω h / δ
  let j_ref : ∀ h : ℝ, ι h → ℝ := fun h i ↦
    if hex : ∃ y ∈ parametricUnitCube d, B_hat h i y ≠ 0
    then G.jacDet (Classical.choose hex) else δ
  have hη_lim : Tendsto η (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_div] using (tendsto_oscModulus_zero G hdiff hΔ_lim).div_const δ
  have hj : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ i : ι h, 0 < j_ref h i := by
    refine Filter.Eventually.of_forall fun h i ↦ ?_
    dsimp only [j_ref]; split_ifs with hex
    · exact lt_of_lt_of_le hδ (hjac_ge _ (Classical.choose_spec hex).1)
    · exact hδ
  have hosc : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ i : ι h, ∀ x ∈ parametricUnitCube d, B_hat h i x ≠ 0 →
        (1 - η h) * j_ref h i ≤ |G.jacDet x| ∧ |G.jacDet x| ≤ (1 + η h) * j_ref h i := by
    filter_upwards [hsupp] with h hsupph i x hx hBx
    have hex : ∃ y ∈ parametricUnitCube d, B_hat h i y ≠ 0 := ⟨x, hx, hBx⟩
    set y := Classical.choose hex
    have hy : y ∈ parametricUnitCube d := (Classical.choose_spec hex).1
    have hj_eq : j_ref h i = G.jacDet y := by dsimp only [j_ref]; split_ifs; rfl
    have hbdd : BddAbove {r : ℝ | ∃ u ∈ parametricUnitCube d, ∃ v ∈ parametricUnitCube d,
        dist u v ≤ Δ h ∧ r = |G.jacDet u - G.jacDet v|} :=
      ⟨M_max + M_max, fun r ⟨u, hu, v, hv, _, hr⟩ ↦
        hr ▸ (abs_sub _ _).trans (add_le_add (hM_max u hu) (hM_max v hv))⟩
    have hdiff_le : |G.jacDet x - G.jacDet y| ≤ ω h :=
      le_csSup hbdd ⟨x, hx, y, hy, hsupph i x hx y hy hBx (Classical.choose_spec hex).2, rfl⟩
    have hω_le : ω h ≤ η h * G.jacDet y := by
      calc ω h = (ω h / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ (ω h / δ) * G.jacDet y := mul_le_mul_of_nonneg_left (hjac_ge y hy)
            (div_nonneg ((abs_nonneg _).trans hdiff_le) hδ.le)
    rw [abs_of_pos (lt_of_lt_of_le hδ (hjac_ge x hx)), hj_eq]
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hdiff_le.trans hω_le)
    exact ⟨by linarith, by linarith⟩
  exact tendsto_singlePatchPrecond_cond_one_of_jacDet_oscillation ι B_hat G.jacDet j_ref η
    hμ hC hη_lim hj hB_nonneg hB_sum hosc hriesz hint_le hM_hat hint0 hint1 hintJ

/-! ### 4. Degree-0 Clamped Uniform B-Spline Helpers and Non-Vacuity Witnesses -/

private lemma clampedUniformKnot_zero_eq (n j : ℕ) (hj : j ≤ n + 1) :
    BSpline.clampedUniformKnot n 0 0 1 j = (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  simpa using clampedUniformKnot_mem_interior_formula (Nat.zero_le n) (Nat.zero_le j) hj

private lemma clampedBasis_zero_of_ne_one (n : ℕ) (i : Fin (n + 1)) {t : ℝ} (ht : t ≠ 1) :
    BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 t =
      (Set.Ico ((i.1 : ℝ) / ((n + 1 : ℕ) : ℝ))
        (((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator (fun _ ↦ (1 : ℝ)) t := by
  have hξn1 : BSpline.clampedUniformKnot n 0 0 1 (n + 1) = 1 :=
    BSpline.clampedUniformKnot_of_ge (Nat.zero_le n) 0 1 le_rfl
  rw [BSpline.clampedBasis_eq_basis_of_ne _ 0 n i.1 (by rwa [hξn1]), BSpline.basis_zero_apply,
    clampedUniformKnot_zero_eq n i.1 (by omega), clampedUniformKnot_zero_eq n (i.1 + 1) (by omega)]
  simp only [Set.indicator_apply, Set.mem_Ico]

private lemma clampedBasis_zero_at_one (n : ℕ) (i : Fin (n + 1)) :
    BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 1 =
      if i.1 = n then 1 else 0 := by
  have hlt : BSpline.clampedUniformKnot n 0 0 1 0 <
      BSpline.clampedUniformKnot n 0 0 1 (n + 1) := by
    rw [BSpline.clampedUniformKnot_of_le n 0 0 1 le_rfl,
      BSpline.clampedUniformKnot_of_ge (Nat.zero_le n) 0 1 le_rfl]
    exact zero_lt_one
  simpa [BSpline.clampedUniformKnot_of_ge (Nat.zero_le n) 0 1 le_rfl] using
    BSpline.clampedBasis_right hlt i.1

private lemma clampedBasis_zero_mem_Icc {n : ℕ} {i : Fin (n + 1)} {t : ℝ}
    (ht : BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 t ≠ 0) :
    t ∈ Set.Icc (BSpline.clampedUniformKnot n 0 0 1 i.1)
      (BSpline.clampedUniformKnot n 0 0 1 (i.1 + 1)) := by
  let ξ := BSpline.clampedUniformKnot n 0 0 1
  have hξn1 : ξ (n + 1) = 1 := BSpline.clampedUniformKnot_of_ge (Nat.zero_le n) 0 1 le_rfl
  by_cases ht1 : t = 1
  · subst ht1
    have hr := clampedBasis_zero_at_one n i
    have hin : i.1 = n := by
      by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hr; exact ht hr
    refine ⟨(BSpline.clampedUniformKnot_mem_Icc n 0 zero_le_one i.1).2, ?_⟩
    change 1 ≤ ξ (i.1 + 1); rw [hin, hξn1]
  · rw [BSpline.clampedBasis_eq_basis_of_ne ξ 0 n i.1 (by rwa [hξn1])] at ht
    exact Set.Ico_subset_Icc_self
      (BSpline.mem_Ico_of_basis_ne_zero (BSpline.monotone_clampedUniformKnot n 0 zero_le_one) ht)

private noncomputable def unitClampedZeroBasis1D (n : ℕ) (i : Fin (n + 1))
    (x : Fin 1 → ℝ) : ℝ :=
  BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 (x 0)

private lemma unitClampedZeroBasis1D_sq (n : ℕ) (i : Fin (n + 1)) (x : Fin 1 → ℝ) :
    unitClampedZeroBasis1D n i x * unitClampedZeroBasis1D n i x = unitClampedZeroBasis1D n i x := by
  dsimp only [unitClampedZeroBasis1D]
  by_cases hx1 : x 0 = 1
  · rw [hx1, clampedBasis_zero_at_one]; split_ifs <;> norm_num
  · rw [clampedBasis_zero_of_ne_one n i hx1]
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num

private lemma unitClampedZeroBasis1D_mul_ne {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j)
    (x : Fin 1 → ℝ) :
    unitClampedZeroBasis1D n i x * unitClampedZeroBasis1D n j x = 0 := by
  wlog hlt : i.1 < j.1 generalizing i j
  · rw [mul_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij).symm)
  dsimp only [unitClampedZeroBasis1D]
  by_cases hx1 : x 0 = 1
  · have hne : i.1 ≠ n := by omega
    rw [hx1, clampedBasis_zero_at_one n i, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  · rw [clampedBasis_zero_of_ne_one n i hx1, clampedBasis_zero_of_ne_one n j hx1]
    by_cases hxi : x 0 ∈ Set.Ico ((i.1 : ℝ) / ((n + 1 : ℕ) : ℝ))
        (((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
    · have hxj : x 0 ∉ Set.Ico ((j.1 : ℝ) / ((n + 1 : ℕ) : ℝ))
          (((j.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun hxj ↦ by
        have hle : ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
            (j.1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by gcongr; omega
        linarith [hxi.2, hxj.1]
      rw [Set.indicator_of_mem hxi, Set.indicator_of_notMem hxj, mul_zero]
    · rw [Set.indicator_of_notMem hxi, zero_mul]

private lemma measurable_unitClampedZeroBasis1D (n : ℕ) (i : Fin (n + 1)) :
    Measurable (unitClampedZeroBasis1D n i) := by
  let s : Set ℝ := Set.Ico ((i.1 : ℝ) / ((n + 1 : ℕ) : ℝ))
    (((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hfun : unitClampedZeroBasis1D n i = fun x : Fin 1 → ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ)) (x 0) +
        ({1} : Set ℝ).indicator (fun _ ↦ if i.1 = n then (1 : ℝ) else 0) (x 0) := by
    ext x; dsimp only [unitClampedZeroBasis1D]
    by_cases hx1 : x 0 = 1
    · have hle1 : ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i.1 + 1 ≤ n + 1))
      have hnot : (1 : ℝ) ∉ s := fun h ↦ absurd h.2 (not_lt_of_ge hle1)
      rw [hx1, clampedBasis_zero_at_one, Set.indicator_of_notMem hnot,
        Set.indicator_of_mem (Set.mem_singleton 1), zero_add]
    · rw [clampedBasis_zero_of_ne_one n i hx1,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx1), add_zero]
  rw [hfun]
  exact ((measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator (measurableSet_singleton 1))).comp (measurable_pi_apply 0)

private lemma integrableOn_unitClampedZeroBasis1D (n : ℕ) (i : Fin (n + 1)) :
    IntegrableOn (unitClampedZeroBasis1D n i) (parametricUnitCube 1) := by
  refine IntegrableOn.of_bound (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    (measurable_unitClampedZeroBasis1D n i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [unitClampedZeroBasis1D]
  have hm := BSpline.monotone_clampedUniformKnot n 0 zero_le_one
  rw [Real.norm_of_nonneg (BSpline.clampedBasis_nonneg hm 0 n i.1 (x 0))]
  exact BSpline.clampedBasis_le_one hm 0 n i.1 (x 0)

private lemma integral_unitClampedZeroBasis1D (n : ℕ) (i : Fin (n + 1)) :
    ∫ x in parametricUnitCube 1, unitClampedZeroBasis1D n i x = 1 / ((n + 1 : ℕ) : ℝ) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpre : parametricUnitCube 1 = e ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [parametricUnitCube_def, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_preimage]
    exact ⟨fun hx ↦ hx 0, fun hx k ↦ by fin_cases k; exact hx⟩
  let s : Set ℝ := Set.Ico ((i.1 : ℝ) / ((n + 1 : ℕ) : ℝ))
    (((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hcongr : ∫ t in Set.Ico (0 : ℝ) 1,
      BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 t =
      ∫ t in Set.Ico (0 : ℝ) 1, s.indicator (fun _ ↦ (1 : ℝ)) t :=
    setIntegral_congr_fun measurableSet_Ico fun t ht ↦ clampedBasis_zero_of_ne_one n i ht.2.ne
  have hinter : Set.Ico (0 : ℝ) 1 ∩ s = s := Set.inter_eq_right.mpr fun t ht ↦
    ⟨le_trans (by positivity) ht.1, ht.2.trans_le
      ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i.1 + 1 ≤ n + 1)))⟩
  have hle : (i.1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    gcongr; omega
  have hfun : unitClampedZeroBasis1D n i = fun x : Fin 1 → ℝ ↦
      BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 (e x) := rfl
  have hint_eq := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 t) (Set.Icc 0 1)
  rw [hpre, hfun]
  refine hint_eq.trans ?_
  rw [integral_Icc_eq_integral_Ico, hcongr, setIntegral_indicator measurableSet_Ico, hinter,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hle]
  push_cast; ring

private lemma parametricMass_unitClampedZeroBasis1D_diag (n : ℕ) :
    parametricMass (unitClampedZeroBasis1D n) =
      Matrix.diagonal (fun _ : Fin (n + 1) ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
  ext i j; rw [parametricMass_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; simp_rw [unitClampedZeroBasis1D_sq]; exact integral_unitClampedZeroBasis1D n i
  · simp [unitClampedZeroBasis1D_mul_ne hij]

/-- **Joint non-vacuity witness** for the single-patch mass preconditioner on degree-`0` clamped
uniform B-splines (`n = 1`, `p = 0`, `ξ = BSpline.clampedUniformKnot 1 0 0 1`) and the 1D
scaling geometry `G(x) = 2x`, verifying regularity, positive definiteness of $\widehat{\mathbf{M}}$
and $\mathbf{M}$, and exact conditioning $\kappa(\boldsymbol{\mathcal{M}}^{-1/2}\mathbf{M}
\boldsymbol{\mathcal{M}}^{-1/2}) \le 1$. -/
theorem exists_singlePatchPrecond_bspline_witness :
    let ξ := BSpline.clampedUniformKnot 1 0 0 1
    let B_hat : Fin 2 → (Fin 1 → ℝ) → ℝ :=
      fun i x ↦ BSpline.clampedBasis ξ 0 1 i.1 (x 0)
    ∃ G : SinglePatchGeometry 1,
      (∀ x ∈ parametricUnitCube 1, DifferentiableAt ℝ G.toFun x) ∧
      G.IsRegular 2 ∧
      (parametricMass B_hat).PosDef ∧
      (physicalMass B_hat G.jacDet).PosDef ∧
      ∃ hPrec :
        (singlePatchPreconditionedMass
          (singlePatchPrecond (parametricMass B_hat) (physicalMass B_hat G.jacDet))
          (physicalMass B_hat G.jacDet)).PosDef,
        hPrec.spectralCond ≤ 1 := by
  intro ξ B_hat
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := (2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  let G : SinglePatchGeometry 1 :=
    { closedDomain := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 2
      toFun := L
      bijOn := ⟨fun x hx k _ ↦ ⟨mul_nonneg (by norm_num) (hx k trivial).1, by
          simp only [L, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
          linarith [(hx k trivial).2]⟩,
        fun x₁ _ x₂ _ h ↦ funext fun k ↦ by
          have hk := congrFun h k
          simp only [L, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
            smul_eq_mul] at hk; linarith,
        fun y hy ↦ ⟨fun k ↦ (1 / 2 : ℝ) * y k, fun k _ ↦
            ⟨mul_nonneg (by norm_num) (hy k trivial).1, by linarith [(hy k trivial).2]⟩,
          funext fun k ↦ by
            simp only [L, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
              smul_eq_mul]; ring⟩⟩
      contDiffOn := L.contDiff.contDiffOn }
  have hdet : ∀ x, G.jacDet x = 2 := fun x ↦ by
    simp only [G, SinglePatchGeometry.jacDet_def, ContinuousLinearMap.fderiv]
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_one]; simp [L]
  have hM_hat_eq : parametricMass B_hat = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change parametricMass (unitClampedZeroBasis1D 1) = _
    rw [parametricMass_unitClampedZeroBasis1D_diag 1]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hM_eq : physicalMass B_hat G.jacDet = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h2 : physicalMass B_hat G.jacDet = (2 : ℝ) • parametricMass B_hat := by
      ext i j; rw [physicalMass_apply, Matrix.smul_apply, parametricMass_apply, smul_eq_mul,
        ← integral_const_mul]
      exact setIntegral_congr_fun
        (parametricUnitCube_def 1 ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        fun x _ ↦ by rw [hdet x]; norm_num; ring
    rw [h2, hM_hat_eq, smul_smul]; norm_num
  have hM_cal_eq : singlePatchPrecond (parametricMass B_hat) (physicalMass B_hat G.jacDet) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [singlePatchPrecond_def, hM_hat_eq, hM_eq]
    have hS : diagSqrtMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        diagInvSqrtMatrix ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Real.sqrt_inv]
    have hsq : (2 : ℝ)⁻¹ * Real.sqrt 2 * Real.sqrt 2 = 1 := by
      rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hS, Matrix.transpose_smul, Matrix.transpose_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hsq]
  obtain ⟨hPrec, hcond⟩ := spectralCond_singlePatchPreconditionedMass_le_of_eps
    (hM_cal_eq ▸ Matrix.PosDef.one) (hM_eq ▸ Matrix.PosDef.one) (ε := 0) zero_lt_one
    (fun c ↦ by rw [hM_cal_eq, hM_eq]; simp)
  norm_num at hcond
  exact ⟨G, fun x _ ↦ L.differentiableAt,
    (SinglePatchGeometry.isRegular_iff G 2).mpr ⟨by norm_num, fun x _ ↦ by rw [hdet x]⟩,
    hM_hat_eq ▸ Matrix.PosDef.one.smul (by norm_num), hM_eq ▸ Matrix.PosDef.one, hPrec, hcond⟩

private noncomputable def quadPatch1D : SinglePatchGeometry 1 where
  closedDomain := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (3 / 2 : ℝ)
  toFun := fun ξ k ↦ ξ k + (1 / 2 : ℝ) * ξ k ^ 2
  bijOn := ⟨fun ξ hξ k _ ↦ ⟨by nlinarith [(hξ k trivial).1],
      by nlinarith [(hξ k trivial).1, (hξ k trivial).2]⟩,
    fun ξ₁ hξ₁ ξ₂ hξ₂ h ↦ funext fun k ↦ by
      have hk := congrFun h k
      rcases mul_eq_zero.mp (by linarith : (ξ₁ k - ξ₂ k) * (1 + (1 / 2 : ℝ) * (ξ₁ k + ξ₂ k)) = 0)
        with hsub | hpos
      · exact sub_eq_zero.mp hsub
      · linarith [(hξ₁ k trivial).1, (hξ₂ k trivial).1],
    fun y hy ↦ ⟨fun k ↦ Real.sqrt (1 + 2 * y k) - 1, fun k _ ↦
      ⟨by have := Real.sqrt_le_sqrt (by linarith [(hy k trivial).1] : 1 ≤ 1 + 2 * y k); simp_all,
       by have := Real.sqrt_le_sqrt (by linarith [(hy k trivial).2] : 1 + 2 * y k ≤ 2 ^ 2)
          rw [Real.sqrt_sq (by norm_num)] at this; linarith⟩,
      funext fun k ↦ by
        have hsq := Real.sq_sqrt (by linarith [(hy k trivial).1] : 0 ≤ 1 + 2 * y k)
        calc (Real.sqrt (1 + 2 * y k) - 1) + (1 / 2 : ℝ) * (Real.sqrt (1 + 2 * y k) - 1) ^ 2
            = (1 / 2 : ℝ) * (Real.sqrt (1 + 2 * y k) ^ 2 - 1) := by ring
          _ = y k := by rw [hsq]; ring⟩⟩
  contDiffOn := (contDiff_pi' (n := 1) fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) k).contDiff.add
      (contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 ↦ ℝ) k).contDiff.pow 2))).contDiffOn

private lemma quadPatch1D_hasFDerivAt (ξ : Fin 1 → ℝ) :
    HasFDerivAt quadPatch1D.toFun ((1 + ξ 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) ξ := by
  rw [hasFDerivAt_pi']; intro k; fin_cases k
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hp₀ : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0) p₀ ξ := p₀.hasFDerivAt
  have hlin : p₀.comp ((1 + ξ 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) =
      p₀ + (1 / 2 : ℝ) • (((2 : ℕ) • ξ 0 ^ (2 - 1)) • p₀) := by ext v; simp [p₀]; ring
  change HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0 + (1 / 2 : ℝ) * x 0 ^ 2)
    (p₀.comp ((1 + ξ 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ))) ξ
  rw [hlin]
  exact hp₀.add ((hp₀.pow 2).const_mul (1 / 2 : ℝ))

private lemma quadPatch1D_jacDet (ξ : Fin 1 → ℝ) : quadPatch1D.jacDet ξ = 1 + ξ 0 := by
  rw [SinglePatchGeometry.jacDet_def, (quadPatch1D_hasFDerivAt ξ).fderiv,
    ← LinearMap.det_toMatrix', Matrix.det_fin_one, LinearMap.toMatrix'_apply]
  change ((1 + ξ 0) • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0 = 1 + ξ 0
  simp

private lemma integrableOn_unitClampedZeroBasis1D_mul_jacDet (n : ℕ) (i j : Fin (n + 1)) :
    IntegrableOn
      (fun x ↦ unitClampedZeroBasis1D n i x * unitClampedZeroBasis1D n j x * |quadPatch1D.jacDet x|)
      (parametricUnitCube 1) := by
  have hj_meas : Measurable (fun x : Fin 1 → ℝ ↦ |quadPatch1D.jacDet x|) := by
    simp_rw [quadPatch1D_jacDet]
    exact continuous_abs.measurable.comp (measurable_const.add (measurable_pi_apply 0))
  have haesm : AEStronglyMeasurable
      (fun x ↦ unitClampedZeroBasis1D n i x * unitClampedZeroBasis1D n j x * |quadPatch1D.jacDet x|)
      (volume.restrict (parametricUnitCube 1)) :=
    (((measurable_unitClampedZeroBasis1D n i).mul
      (measurable_unitClampedZeroBasis1D n j)).mul hj_meas).aestronglyMeasurable
  refine IntegrableOn.of_bound (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top haesm 2
    (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_)
  dsimp only [unitClampedZeroBasis1D]
  have hm := BSpline.monotone_clampedUniformKnot n 0 zero_le_one
  have hBi0 := BSpline.clampedBasis_nonneg hm 0 n i.1 (x 0)
  have hBj0 := BSpline.clampedBasis_nonneg hm 0 n j.1 (x 0)
  have hle1 : BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n i.1 (x 0) *
      BSpline.clampedBasis (BSpline.clampedUniformKnot n 0 0 1) 0 n j.1 (x 0) ≤ 1 :=
    (mul_le_of_le_one_left hBj0 (BSpline.clampedBasis_le_one hm 0 n i.1 (x 0))).trans
      (BSpline.clampedBasis_le_one hm 0 n j.1 (x 0))
  have hj2 : |quadPatch1D.jacDet x| ≤ 2 := by
    rw [quadPatch1D_jacDet, abs_of_nonneg (by linarith [(hx 0 trivial).1])]
    linarith [(hx 0 trivial).2]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hBi0 hBj0) (abs_nonneg _))]
  exact (mul_le_mul hle1 hj2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma unitClampedZeroBasis1D_riesz (n : ℕ) (u : Fin (n + 1) → ℝ) :
    1 * ∑ i : Fin (n + 1), u i ^ 2 * parametricMass (unitClampedZeroBasis1D n) i i ≤
      dotProduct u (parametricMass (unitClampedZeroBasis1D n) *ᵥ u) := by
  rw [one_mul, parametricMass_unitClampedZeroBasis1D_diag]
  simp only [Matrix.diagonal_apply_eq, Matrix.mulVec_diagonal, dotProduct]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma unitClampedZeroBasis1D_int_le (n : ℕ) (i : Fin (n + 1)) :
    ∫ x in parametricUnitCube 1, unitClampedZeroBasis1D n i x ≤
      1 * parametricMass (unitClampedZeroBasis1D n) i i := by
  rw [one_mul, parametricMass_unitClampedZeroBasis1D_diag, Matrix.diagonal_apply_eq,
    integral_unitClampedZeroBasis1D]

private lemma unitClampedZeroBasis1D_posDef (n : ℕ) :
    (parametricMass (unitClampedZeroBasis1D n)).PosDef :=
  parametricMass_unitClampedZeroBasis1D_diag n ▸ Matrix.PosDef.diagonal fun _ ↦ by positivity

private lemma unitClampedZeroBasis1D_integrableOn_mul (n : ℕ) (i j : Fin (n + 1)) :
    IntegrableOn (fun x ↦ unitClampedZeroBasis1D n i x * unitClampedZeroBasis1D n j x)
      (parametricUnitCube 1) := by
  rcases eq_or_ne i j with rfl | hij
  · simpa only [unitClampedZeroBasis1D_sq] using integrableOn_unitClampedZeroBasis1D n i
  · simp only [unitClampedZeroBasis1D_mul_ne hij, integrableOn_zero]

private lemma unitClampedZeroBasis1D_support_dist (n : ℕ) (i : Fin (n + 1)) {x y : Fin 1 → ℝ}
    (hx : unitClampedZeroBasis1D n i x ≠ 0) (hy : unitClampedZeroBasis1D n i y ≠ 0) :
    dist x y ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  have hstep : BSpline.clampedUniformKnot n 0 0 1 (i.1 + 1) -
      BSpline.clampedUniformKnot n 0 0 1 i.1 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [clampedUniformKnot_step_eq (Nat.zero_le n) i.1]; split_ifs <;> [exact le_rfl; positivity]
  rw [dist_pi_le_iff (by positivity)]; intro k; fin_cases k; change |x 0 - y 0| ≤ _; rw [abs_le]
  have hsub1 := sub_le_sub (clampedBasis_zero_mem_Icc hx).1 (clampedBasis_zero_mem_Icc hy).2
  exact ⟨(neg_le_neg hstep).trans ((neg_sub _ _).trans_le hsub1),
    (sub_le_sub (clampedBasis_zero_mem_Icc hx).2 (clampedBasis_zero_mem_Icc hy).1).trans hstep⟩

/-- **Varying-mesh, non-constant-Jacobian asymptotic non-vacuity witness**: on the 1D quadratic
geometry $G(\xi) = \xi + \frac{1}{2}\xi^2$ (`G.IsRegular 1`, non-constant Jacobian determinant
$\det(DG(\xi)) = 1 + \xi$) and mesh-varying degree-`0` clamped uniform B-splines with
$n(h) = \lceil 1/h \rceil$ subintervals on $[0, 1]$, all hypotheses of
`tendsto_singlePatchPrecond_cond_one_of_regular_geometry` hold with $\mu_{\min} = 1$,
$C_{\mathrm{int}} = 1$, and $\Delta(h) = h$, yielding
$\lim_{h \to 0^+} \kappa(\boldsymbol{\mathcal{M}}(h)^{-1/2} \mathbf{M}(h)
\boldsymbol{\mathcal{M}}(h)^{-1/2}) = 1$. -/
theorem exists_tendsto_singlePatchPrecond_bspline_witness :
    let ι : ℝ → Type := fun h ↦ Fin (Nat.ceil (1 / h) + 1)
    let B_hat : ∀ h : ℝ, ι h → (Fin 1 → ℝ) → ℝ := fun h i x ↦
      BSpline.clampedBasis (BSpline.clampedUniformKnot (Nat.ceil (1 / h)) 0 0 1)
        0 (Nat.ceil (1 / h)) i.1 (x 0)
    ∃ G : SinglePatchGeometry 1,
      (∀ ξ ∈ parametricUnitCube 1, DifferentiableAt ℝ G.toFun ξ) ∧
      G.IsRegular 1 ∧
      G.jacDet ![0] ≠ G.jacDet ![1] ∧
      Tendsto
        (fun h : ℝ ↦
          let M_hat := parametricMass (B_hat h)
          let M := physicalMass (B_hat h) G.jacDet
          let M_cal := singlePatchPrecond M_hat M
          @dite ℝ ((singlePatchPreconditionedMass M_cal M).PosDef)
            (Classical.propDecidable _) (fun hPrec ↦ hPrec.spectralCond) (fun _ ↦ 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  intro ι B_hat
  have hdiff1 : ∀ ξ ∈ parametricUnitCube 1, DifferentiableAt ℝ quadPatch1D.toFun ξ :=
    fun ξ _ ↦ (quadPatch1D_hasFDerivAt ξ).differentiableAt
  have hreg1 : quadPatch1D.IsRegular 1 := (SinglePatchGeometry.isRegular_iff quadPatch1D 1).mpr
    ⟨zero_lt_one, fun ξ hξ ↦ by rw [quadPatch1D_jacDet]; linarith [(hξ 0 trivial).1]⟩
  refine ⟨quadPatch1D, hdiff1, hreg1, by simp [quadPatch1D_jacDet], ?_⟩
  refine tendsto_singlePatchPrecond_cond_one_of_regular_geometry quadPatch1D hreg1 hdiff1
    ι B_hat (fun h ↦ h) zero_lt_one zero_lt_one
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h (hh : 0 < h) i x _ y _ hBx hBy ↦
      (unitClampedZeroBasis1D_support_dist (Nat.ceil (1 / h)) i hBx hBy).trans
        ((one_div_le_one_div_of_le (one_div_pos.mpr hh) ((Nat.le_ceil (1 / h)).trans
          (by exact_mod_cast Nat.le_succ (Nat.ceil (1 / h))))).trans_eq (one_div_one_div h))))
    (Eventually.of_forall fun h i x ↦ BSpline.clampedBasis_nonneg
      (BSpline.monotone_clampedUniformKnot _ 0 zero_le_one) 0 _ i.1 (x 0))
    (Eventually.of_forall fun h x hx ↦ (BSpline.sum_clampedBasis_clampedUniformKnot_eq_one
      (Nat.zero_le _) zero_lt_one (hx 0 trivial)).le)
    (Eventually.of_forall fun h u ↦ unitClampedZeroBasis1D_riesz _ u)
    (Eventually.of_forall fun h i ↦ unitClampedZeroBasis1D_int_le _ i)
    (Eventually.of_forall fun h ↦ unitClampedZeroBasis1D_posDef _)
    (Eventually.of_forall fun h i j ↦ unitClampedZeroBasis1D_integrableOn_mul _ i j)
    (Eventually.of_forall fun h i ↦ integrableOn_unitClampedZeroBasis1D _ i)
    (Eventually.of_forall fun h i j ↦ integrableOn_unitClampedZeroBasis1D_mul_jacDet _ i j)

end Papers.arxiv_2102_11536
