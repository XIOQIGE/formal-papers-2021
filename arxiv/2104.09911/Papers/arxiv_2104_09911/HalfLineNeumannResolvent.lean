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

public import Papers.arxiv_2104_09911.Defs

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Domain Density, Symmetry, and Explicit Half-Line / Tricrystal Neumann Resolvents

Supporting real-Hilbert-space functional analysis for the tricrystal Laplacian family
(`arXiv:2104.09911`, Section 2 and Proposition `\ref{T}`):

1. **Domain density**: smooth compactly supported test functions on `(0, ∞)` embed into
   `D(T) ⊆ D(T_λ), D(T_∞)`, proving `dense_tricrystalSymDom`, `dense_tricrystalDeltaPrimeDom`,
   and `dense_tricrystalNeumannDom`.
2. **Symmetric Green identity & nonnegativity**: `tricrystalSecondDeriv_inner_sub_inner`,
   `tricrystalSecondDeriv_inner_eq`, formal symmetry of `T`, `T_λ`, `T_∞`, and nonnegativity of
   `T`, `T_∞`, and `T_λ` (`λ ≥ 0`).
3. **Explicit 1D half-line Neumann resolvent**: `halfLineNeumannSol`, `halfLineNeumannSolCLM`, and
   `halfLineNeumannResolventCLM` inverting `-u'' + k² u = g` (`k > 0`) with `u'(0) = 0`,
   via Fubini/Tonelli, Schur's `L²` bound, and interval-integral primitives.
4. **Tricrystal Neumann resolvent and self-adjointness**: `tricrystalNeumannResolventH2CLM`,
   `tricrystalNeumannResolventCLM`, `isResolventAt_tricrystalLaplacianNeumann`,
   `isSelfAdjoint_tricrystalLaplacianNeumann`, and
   `isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2`.

## Main declarations

* `dense_tricrystalSymDom`, `dense_tricrystalDeltaPrimeDom`, `dense_tricrystalNeumannDom`
* `isFormalAdjoint_tricrystalLaplacian`, `isFormalAdjoint_tricrystalLaplacianExt`,
  `isFormalAdjoint_tricrystalLaplacianNeumann`
* `isNonnegative_tricrystalLaplacian`, `isNonnegative_tricrystalLaplacianExt_of_nonneg`,
  `isNonnegative_tricrystalLaplacianNeumann`
* `halfLineNeumannSol`, `halfLineNeumannSolCLM`, `halfLineNeumannResolventCLM`
* `tricrystalNeumannResolventH2CLM`, `tricrystalNeumannResolventCLM`,
  `isResolventAt_tricrystalLaplacianNeumann`, `isSelfAdjoint_tricrystalLaplacianNeumann`,
  `isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (W1p Wkp)
open TauCeti.W1p (halfLineOpens halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2SecondDeriv halfLineH2SecondDerivL halfLineH2Val
  halfLineH2ValueL ofHalfLineH2ContDiff)

/-! ### 1. Density of `D(T)`, `D(T_λ)`, and `D(T_∞)` in `L²(Y)` -/

private theorem setIntegral_halfLineOpens (f : ℝ → ℝ) :
    ∫ x in (halfLineOpens : Set ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
  rw [TauCeti.W1p.coe_halfLineOpens]

private theorem ae_halfLineOpens_iff {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (halfLineOpens : Set ℝ), P x) ↔
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by
  rw [TauCeti.W1p.coe_halfLineOpens]

private theorem notMem_tsupport_deriv_of_notMem {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport g) :
    x ∉ tsupport (deriv g) :=
  fun h ↦ hx (tsupport_deriv_subset h)

private theorem eq_zero_of_notMem_tsupport {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport g) : g x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

private theorem testFun_h2_memLp {g : ℝ → ℝ} (hg_c : HasCompactSupport g) (hg_cont : Continuous g) :
    MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (hg_cont.memLp_of_hasCompactSupport hg_c).restrict _

private def testFunToHalfLineH2 (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    HalfLineH2 :=
  let g' : ℝ → ℝ := deriv g
  let g'' : ℝ → ℝ := deriv g'
  have h1 : Differentiable ℝ g ∧ ContDiff ℝ ∞ g' := contDiff_infty_iff_deriv.mp hg
  have h2 : Differentiable ℝ g' ∧ ContDiff ℝ ∞ g'' := contDiff_infty_iff_deriv.mp h1.2
  ofHalfLineH2ContDiff
    hg.continuous.continuousOn h1.2.continuous.continuousOn
    (testFun_h2_memLp hgc hg.continuous)
    (testFun_h2_memLp hgc.deriv h1.2.continuous)
    (testFun_h2_memLp hgc.deriv.deriv h2.2.continuous)
    (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (h1.1 x).hasDerivAt)
      (h1.2.continuous.intervalIntegrable a b)).symm)
    (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (h2.1 x).hasDerivAt)
      (h2.2.continuous.intervalIntegrable a b)).symm)

private theorem halfLineH2Val_testFunToHalfLineH2_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 0) :
    halfLineH2Val (testFunToHalfLineH2 g hg hgc) 0 = 0 := by
  rw [testFunToHalfLineH2, TauCeti.Wkp.halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ le_rfl]
  exact eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl (0 : ℝ) (hgs h)

private theorem halfLineH2Deriv_testFunToHalfLineH2_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 0) :
    halfLineH2Deriv (testFunToHalfLineH2 g hg hgc) 0 = 0 := by
  rw [testFunToHalfLineH2, TauCeti.Wkp.halfLineH2Deriv_ofHalfLineH2ContDiff _ _ _ _ _ _ _ le_rfl]
  exact eq_zero_of_notMem_tsupport
    (notMem_tsupport_deriv_of_notMem fun h ↦ lt_irrefl (0 : ℝ) (hgs h))

private theorem value_testFunToHalfLineH2_ae {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    (halfLineH2ValueL (testFunToHalfLineH2 g hg hgc) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] g := by
  rw [TauCeti.Wkp.halfLineH2ValueL_apply]
  exact (W1p.value_ae_eq_halfLineEval _).trans <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← TauCeti.Wkp.halfLineH2Val_def, testFunToHalfLineH2,
      TauCeti.Wkp.halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ (mem_Ioi.mp hx).le]

/-- The minimal symmetric domain `D(T)` is dense in `L²(Y)`. -/
theorem dense_tricrystalSymDom (c : Fin 3 → ℝ) :
    Dense (tricrystalSymDom c : Set TricrystalL2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  ext j : 1
  rw [PiLp.zero_apply]
  apply Lp.ext
  have hzero : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (f j : ℝ → ℝ) x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine halfLineOpens.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Lp.locallyIntegrableOn (f j) (by simp)) fun g hg hgc hgs ↦ ?_
    let v : HalfLineH2 := testFunToHalfLineH2 g hg hgc
    let u : TricrystalH2 := WithLp.toLp 2 fun k ↦ if k = j then v else 0
    have hu_apply : ∀ k : Fin 3, u k = if k = j then v else 0 := fun _ ↦ rfl
    have hu_sym : InTricrystalSymDom c u := by
      refine ⟨fun k ↦ ?_, Finset.sum_eq_zero fun k _ ↦ ?_⟩
      · rw [hu_apply k]
        split_ifs with hk
        · subst hk
          rw [halfLineH2Deriv_testFunToHalfLineH2_zero hg hgc hgs, mul_zero]
        · simp
      · rw [hu_apply k]
        split_ifs with hk
        · subst hk
          rw [halfLineH2Val_testFunToHalfLineH2_zero hg hgc hgs, mul_zero]
        · simp
    have hmem : tricrystalH2ToL2CLM u ∈ tricrystalSymDom c :=
      (mem_tricrystalSymDom_iff c _).mpr ⟨u, hu_sym, rfl⟩
    have hinner : ⟪tricrystalH2ToL2CLM u, f⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ f).mp hf _ hmem
    rw [tricrystalL2_inner_eq] at hinner
    have hsingle : ∀ k : Fin 3, ⟪tricrystalH2ToL2CLM u k, f k⟫_ℝ =
        if k = j then ⟪halfLineH2ValueL v, f j⟫_ℝ else 0 := fun k ↦ by
      rw [tricrystalH2ToL2CLM_apply, hu_apply k]
      split_ifs with hk
      · subst hk; rfl
      · simp
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ] at hinner
    change ⟪halfLineH2ValueL v, f j⟫_ℝ = 0 at hinner
    rw [L2.inner_def, setIntegral_halfLineOpens] at hinner
    calc ∫ x : ℝ, g x • (f j : ℝ → ℝ) x
        = ∫ x in Ioi (0 : ℝ), g x * (f j : ℝ → ℝ) x := by
          rw [← integral_indicator measurableSet_Ioi]
          congr 1; funext x
          by_cases hx : x ∈ Ioi (0 : ℝ)
          · simp [hx]
          · have hgx : g x = 0 := eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)
            simp [hx, hgx]
      _ = ∫ x in Ioi (0 : ℝ),
            ⟪(halfLineH2ValueL v : ℝ → ℝ) x, (f j : ℝ → ℝ) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [value_testFunToHalfLineH2_ae hg hgc] with x hx
          have hxv : (halfLineH2ValueL v : ℝ → ℝ) x = g x := hx
          rw [hxv, RCLike.inner_apply, conj_trivial, mul_comm]
      _ = 0 := hinner
  have hzero' : (f j : ℝ → ℝ) =ᵐ[volume.restrict (halfLineOpens : Set ℝ)] 0 :=
    ae_halfLineOpens_iff.mpr hzero
  have hz0 : (0 : ℝ → ℝ) =ᵐ[volume.restrict (halfLineOpens : Set ℝ)]
      ((0 : HalfLineL2) : ℝ → ℝ) :=
    (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ))).symm
  exact EventuallyEq.trans hzero' hz0

/-- The δ'-interaction domain `D(T_λ)` is dense in `L²(Y)`. -/
theorem dense_tricrystalDeltaPrimeDom (c : Fin 3 → ℝ) (lam : ℝ) :
    Dense (tricrystalDeltaPrimeDom c lam : Set TricrystalL2) :=
  (dense_tricrystalSymDom c).mono (tricrystalSymDom_le_deltaPrimeDom c lam)

/-- The uncoupled Neumann domain `D(T_∞)` is dense in `L²(Y)`. -/
theorem dense_tricrystalNeumannDom (c : Fin 3 → ℝ) :
    Dense (tricrystalNeumannDom c : Set TricrystalL2) :=
  (dense_tricrystalSymDom c).mono (tricrystalSymDom_le_neumannDom c)

/-! ### 2. Green Identity, Formal Symmetry, and Nonnegativity -/

/-- Boundary Green identity for `tricrystalSecondDerivCLM` on `H²(Y)`. -/
theorem tricrystalSecondDeriv_inner_sub_inner (c : Fin 3 → ℝ) (u v : TricrystalH2) :
    ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM v⟫_ℝ -
        ⟪tricrystalH2ToL2CLM u, tricrystalSecondDerivCLM c v⟫_ℝ =
      ∑ j : Fin 3, ((c j * halfLineH2Deriv (u j) 0) * (c j * halfLineH2Val (v j) 0) -
        (c j * halfLineH2Val (u j) 0) * (c j * halfLineH2Deriv (v j) 0)) := by
  rw [tricrystalL2_inner_eq, tricrystalL2_inner_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tricrystalSecondDerivCLM_apply, tricrystalSecondDerivCLM_apply,
    tricrystalH2ToL2CLM_apply, tricrystalH2ToL2CLM_apply, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, L2.inner_def, L2.inner_def, setIntegral_halfLineOpens,
    setIntegral_halfLineOpens]
  have hiu : IntegrableOn (fun x ↦ -(c j ^ 2) *
      (halfLineH2SecondDeriv (u j) x * halfLineH2Val (v j) x)) (Ioi 0) volume := by
    refine ((TauCeti.Wkp.memLp_halfLineH2SecondDeriv (u j)).integrable_mul
      ((Lp.memLp (W1p.value (TauCeti.Wkp.halfLineH2ToH1L (v j)))).ae_eq
        (W1p.value_ae_eq_halfLineEval _))).const_mul _
  have hiv : IntegrableOn (fun x ↦ -(c j ^ 2) *
      (halfLineH2Val (u j) x * halfLineH2SecondDeriv (v j) x)) (Ioi 0) volume := by
    refine (((Lp.memLp (W1p.value (TauCeti.Wkp.halfLineH2ToH1L (u j)))).ae_eq
      (W1p.value_ae_eq_halfLineEval _)).integrable_mul
        (TauCeti.Wkp.memLp_halfLineH2SecondDeriv (v j))).const_mul _
  have hlhs : -(c j ^ 2) * ∫ x in Ioi (0 : ℝ),
      ⟪(halfLineH2SecondDerivL (u j) : ℝ → ℝ) x,
        (halfLineH2ValueL (v j) : ℝ → ℝ) x⟫_ℝ =
      ∫ x in Ioi (0 : ℝ), -(c j ^ 2) *
        (halfLineH2SecondDeriv (u j) x * halfLineH2Val (v j) x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    have hv := W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (v j))
    rw [← TauCeti.Wkp.halfLineH2ValueL_apply] at hv
    filter_upwards [hv] with x hvx
    change -(c j ^ 2) * ((halfLineH2ValueL (v j) : ℝ → ℝ) x *
      halfLineH2SecondDeriv (u j) x) = _
    rw [hvx, ← TauCeti.Wkp.halfLineH2Val_def, mul_comm (halfLineH2Val (v j) x)]
  have hrhs : -(c j ^ 2) * ∫ x in Ioi (0 : ℝ),
      ⟪(halfLineH2ValueL (u j) : ℝ → ℝ) x,
        (halfLineH2SecondDerivL (v j) : ℝ → ℝ) x⟫_ℝ =
      ∫ x in Ioi (0 : ℝ), -(c j ^ 2) *
        (halfLineH2Val (u j) x * halfLineH2SecondDeriv (v j) x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    have hu := W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    rw [← TauCeti.Wkp.halfLineH2ValueL_apply] at hu
    filter_upwards [hu] with x hux
    change -(c j ^ 2) * (halfLineH2SecondDeriv (v j) x *
      (halfLineH2ValueL (u j) : ℝ → ℝ) x) = _
    rw [hux, ← TauCeti.Wkp.halfLineH2Val_def, mul_comm (halfLineH2SecondDeriv (v j) x)]
  rw [hlhs, hrhs, ← integral_sub hiu hiv]
  have hgreen := TauCeti.Wkp.integral_halfLine_sturm_green (u j) (v j)
  have hcongr : ∫ x in Ioi (0 : ℝ), (-(c j ^ 2) *
        (halfLineH2SecondDeriv (u j) x * halfLineH2Val (v j) x) -
        -(c j ^ 2) * (halfLineH2Val (u j) x * halfLineH2SecondDeriv (v j) x)) =
      c j ^ 2 * ∫ x in Ioi (0 : ℝ), (-halfLineH2SecondDeriv (u j) x * halfLineH2Val (v j) x +
        halfLineH2Val (u j) x * halfLineH2SecondDeriv (v j) x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hcongr, hgreen]
  ring

/-- Quadratic-form identity `⟪T u, u⟫ = ∑ j, c_j² (u_j'(0) u_j(0) + ∫ (u_j')²)` on `H²(Y)`. -/
theorem tricrystalSecondDeriv_inner_eq (c : Fin 3 → ℝ) (u : TricrystalH2) :
    ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM u⟫_ℝ =
      ∑ j : Fin 3, ((c j * halfLineH2Deriv (u j) 0) * (c j * halfLineH2Val (u j) 0) +
        c j ^ 2 * ∫ x in Ioi (0 : ℝ), (halfLineH2Deriv (u j) x) ^ 2) := by
  rw [tricrystalL2_inner_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tricrystalSecondDerivCLM_apply, tricrystalH2ToL2CLM_apply, inner_smul_left,
    starRingEnd_apply, star_trivial, L2.inner_def, setIntegral_halfLineOpens]
  have hibp := TauCeti.Wkp.integral_secondDeriv_mul_halfLineEval (u j)
    (TauCeti.Wkp.halfLineH2ToH1L (u j))
  have h1 : -(c j ^ 2) * ∫ x in Ioi (0 : ℝ),
      ⟪(halfLineH2SecondDerivL (u j) : ℝ → ℝ) x,
        (halfLineH2ValueL (u j) : ℝ → ℝ) x⟫_ℝ =
      -(c j ^ 2) * ∫ x in Ioi (0 : ℝ),
        halfLineH2SecondDeriv (u j) x * halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j)) x := by
    congr 1
    refine integral_congr_ae ?_
    have hu := W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    rw [← TauCeti.Wkp.halfLineH2ValueL_apply] at hu
    filter_upwards [hu] with x hux
    change (halfLineH2ValueL (u j) : ℝ → ℝ) x * halfLineH2SecondDeriv (u j) x = _
    rw [hux, mul_comm]
  have h2 : ∫ x in Ioi (0 : ℝ), halfLineH2Deriv (u j) x *
        (W1p.gradient (TauCeti.Wkp.halfLineH2ToH1L (u j)) : ℝ → ℝ) x =
      ∫ x in Ioi (0 : ℝ), (halfLineH2Deriv (u j) x) ^ 2 := by
    refine integral_congr_ae ?_
    have hg := TauCeti.Wkp.gradient_ae_eq_halfLineH2Deriv (u j)
    rw [TauCeti.Wkp.halfLineH2DerivL_apply] at hg
    filter_upwards [hg] with x hgx
    rw [hgx, sq]
  rw [h1, hibp, h2, ← TauCeti.Wkp.halfLineH2Val_def]
  ring

/-- The minimal operator `T` (`tricrystalLaplacian c`) is formally symmetric. -/
theorem isFormalAdjoint_tricrystalLaplacian (c : Fin 3 → ℝ) :
    (tricrystalLaplacian c).IsFormalAdjoint (tricrystalLaplacian c) := by
  intro x y
  have hx0 : (x : TricrystalL2) ∈ tricrystalSymDom c := tricrystalLaplacian_domain c ▸ x.property
  have hy0 : (y : TricrystalL2) ∈ tricrystalSymDom c := tricrystalLaplacian_domain c ▸ y.property
  obtain ⟨u, hu, hux⟩ := (mem_tricrystalSymDom_iff c _).mp hx0
  obtain ⟨v, hv, hvy⟩ := (mem_tricrystalSymDom_iff c _).mp hy0
  have hxm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacian c).domain := hux.symm ▸ x.property
  have hym : tricrystalH2ToL2CLM v ∈ (tricrystalLaplacian c).domain := hvy.symm ▸ y.property
  have hx' : x = ⟨tricrystalH2ToL2CLM u, hxm⟩ := Subtype.ext hux.symm
  have hy' : y = ⟨tricrystalH2ToL2CLM v, hym⟩ := Subtype.ext hvy.symm
  rw [hx', hy', tricrystalLaplacian_apply hxm, tricrystalLaplacian_apply hym, ← sub_eq_zero]
  change ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM v⟫_ℝ -
    ⟪tricrystalH2ToL2CLM u, tricrystalSecondDerivCLM c v⟫_ℝ = 0
  rw [tricrystalSecondDeriv_inner_sub_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hu.1 j, hv.1 j, zero_mul, mul_zero, sub_self]

/-- The δ'-interaction extension `T_λ` (`tricrystalLaplacianExt c lam`) is formally symmetric. -/
theorem isFormalAdjoint_tricrystalLaplacianExt (c : Fin 3 → ℝ) (lam : ℝ) :
    (tricrystalLaplacianExt c lam).IsFormalAdjoint (tricrystalLaplacianExt c lam) := by
  intro x y
  have hx0 : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam :=
    tricrystalLaplacianExt_domain c lam ▸ x.property
  have hy0 : (y : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam :=
    tricrystalLaplacianExt_domain c lam ▸ y.property
  obtain ⟨u, hu, hux⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx0
  obtain ⟨v, hv, hvy⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hy0
  have hxm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianExt c lam).domain := hux.symm ▸ x.property
  have hym : tricrystalH2ToL2CLM v ∈ (tricrystalLaplacianExt c lam).domain := hvy.symm ▸ y.property
  have hx' : x = ⟨tricrystalH2ToL2CLM u, hxm⟩ := Subtype.ext hux.symm
  have hy' : y = ⟨tricrystalH2ToL2CLM v, hym⟩ := Subtype.ext hvy.symm
  rw [hx', hy', tricrystalLaplacianExt_apply hxm, tricrystalLaplacianExt_apply hym, ← sub_eq_zero]
  change ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM v⟫_ℝ -
    ⟪tricrystalH2ToL2CLM u, tricrystalSecondDerivCLM c v⟫_ℝ = 0
  rw [tricrystalSecondDeriv_inner_sub_inner]
  have hu' : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
    intro j; fin_cases j
    · rfl
    · exact hu.1.symm
    · exact (hu.1.trans hu.2.1).symm
  have hv' : ∀ j : Fin 3, c j * halfLineH2Deriv (v j) 0 = c 0 * halfLineH2Deriv (v 0) 0 := by
    intro j; fin_cases j
    · rfl
    · exact hv.1.symm
    · exact (hv.1.trans hv.2.1).symm
  simp_rw [hu', hv']
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hu.2.2, hv.2.2]
  ring

/-- The uncoupled Neumann extension `T_∞` (`tricrystalLaplacianNeumann c`) is formally symmetric. -/
theorem isFormalAdjoint_tricrystalLaplacianNeumann (c : Fin 3 → ℝ) :
    (tricrystalLaplacianNeumann c).IsFormalAdjoint (tricrystalLaplacianNeumann c) := by
  intro x y
  have hx0 : (x : TricrystalL2) ∈ tricrystalNeumannDom c :=
    tricrystalLaplacianNeumann_domain c ▸ x.property
  have hy0 : (y : TricrystalL2) ∈ tricrystalNeumannDom c :=
    tricrystalLaplacianNeumann_domain c ▸ y.property
  obtain ⟨u, hu, hux⟩ := (mem_tricrystalNeumannDom_iff c _).mp hx0
  obtain ⟨v, hv, hvy⟩ := (mem_tricrystalNeumannDom_iff c _).mp hy0
  have hxm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianNeumann c).domain := hux.symm ▸ x.property
  have hym : tricrystalH2ToL2CLM v ∈ (tricrystalLaplacianNeumann c).domain := hvy.symm ▸ y.property
  have hx' : x = ⟨tricrystalH2ToL2CLM u, hxm⟩ := Subtype.ext hux.symm
  have hy' : y = ⟨tricrystalH2ToL2CLM v, hym⟩ := Subtype.ext hvy.symm
  rw [hx', hy', tricrystalLaplacianNeumann_apply hxm, tricrystalLaplacianNeumann_apply hym,
    ← sub_eq_zero]
  change ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM v⟫_ℝ -
    ⟪tricrystalH2ToL2CLM u, tricrystalSecondDerivCLM c v⟫_ℝ = 0
  rw [tricrystalSecondDeriv_inner_sub_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hu j, hv j, zero_mul, mul_zero, sub_self]

/-- The minimal operator `T` is nonnegative (`T ≥ 0`). -/
theorem isNonnegative_tricrystalLaplacian (c : Fin 3 → ℝ) :
    (tricrystalLaplacian c).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]
  intro x
  have hx0 : (x : TricrystalL2) ∈ tricrystalSymDom c := tricrystalLaplacian_domain c ▸ x.property
  obtain ⟨u, hu, hux⟩ := (mem_tricrystalSymDom_iff c _).mp hx0
  have hxm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacian c).domain := hux.symm ▸ x.property
  have hx' : x = ⟨tricrystalH2ToL2CLM u, hxm⟩ := Subtype.ext hux.symm
  rw [hx', tricrystalLaplacian_apply hxm, real_inner_comm]
  change 0 ≤ ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM u⟫_ℝ
  rw [tricrystalSecondDeriv_inner_eq]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [hu.1 j, zero_mul, zero_add]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- For `λ ≥ 0`, the δ'-interaction extension `T_λ` is nonnegative (`T_λ ≥ 0`). -/
theorem isNonnegative_tricrystalLaplacianExt_of_nonneg (c : Fin 3 → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : (tricrystalLaplacianExt c lam).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]
  intro x
  have hx0 : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam :=
    tricrystalLaplacianExt_domain c lam ▸ x.property
  obtain ⟨u, hu, hux⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx0
  have hxm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianExt c lam).domain := hux.symm ▸ x.property
  have hx' : x = ⟨tricrystalH2ToL2CLM u, hxm⟩ := Subtype.ext hux.symm
  rw [hx', tricrystalLaplacianExt_apply hxm, real_inner_comm]
  change 0 ≤ ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM u⟫_ℝ
  rw [tricrystalSecondDeriv_inner_eq]
  have hu' : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
    intro j; fin_cases j
    · rfl
    · exact hu.1.symm
    · exact (hu.1.trans hu.2.1).symm
  rw [Finset.sum_add_distrib]
  simp_rw [hu', ← Finset.mul_sum, hu.2.2]
  refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  calc 0 ≤ lam * (c 0 * halfLineH2Deriv (u 0) 0) ^ 2 := mul_nonneg hlam (sq_nonneg _)
    _ = (c 0 * halfLineH2Deriv (u 0) 0) * (lam * (c 0 * halfLineH2Deriv (u 0) 0)) := by ring

/-- The uncoupled Neumann extension `T_∞` is nonnegative (`T_∞ ≥ 0`). -/
theorem isNonnegative_tricrystalLaplacianNeumann (c : Fin 3 → ℝ) :
    (tricrystalLaplacianNeumann c).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]
  intro x
  have hx0 : (x : TricrystalL2) ∈ tricrystalNeumannDom c :=
    tricrystalLaplacianNeumann_domain c ▸ x.property
  obtain ⟨u, hu, hux⟩ := (mem_tricrystalNeumannDom_iff c _).mp hx0
  have hxm : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianNeumann c).domain := hux.symm ▸ x.property
  have hx' : x = ⟨tricrystalH2ToL2CLM u, hxm⟩ := Subtype.ext hux.symm
  rw [hx', tricrystalLaplacianNeumann_apply hxm, real_inner_comm]
  change 0 ≤ ⟪tricrystalSecondDerivCLM c u, tricrystalH2ToL2CLM u⟫_ℝ
  rw [tricrystalSecondDeriv_inner_eq]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [hu j, zero_mul, zero_add]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ### 3. Explicit 1D Half-Line Neumann Resolvent `-u'' + k² u = g`, `u'(0) = 0` -/

private theorem intervalIntegral_mul_primitive_left {a b : ℝ} (hab : a ≤ b)
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) (hψ : IntervalIntegrable ψ volume a b) :
    ∫ x in a..b, φ x * (∫ t in a..x, ψ t) =
      ∫ t in a..b, (∫ x in t..b, φ x) * ψ t := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ if t ≤ x then φ x * ψ t else 0
  have hφ_int : IntegrableOn φ (Ioc a b) volume :=
    (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hψ_int : IntegrableOn ψ (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hψ
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ φ p.1 * ψ p.2) (Ioc a b ×ˢ Ioc a b) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hφ_int.mul_prod hψ_int
  have hF_int : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc a b) volume := by
    rw [uIoc_of_le hab]
    have hEq : F.uncurry = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ φ p.1 * ψ p.2) := by
      ext ⟨x, t⟩; simp [F, Set.indicator_apply]
    rw [hEq]
    exact hprod.indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
  have hLHS : ∫ x in a..b, φ x * (∫ t in a..x, ψ t) = ∫ x in a..b, ∫ t in a..b, F x t := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    have hFx_int : IntegrableOn (F x) (Ioc a b) volume := by
      have hEq : F x = (Iic x).indicator (fun t ↦ φ x * ψ t) := by
        ext t; simp [F, Set.indicator_apply]
      rw [hEq]; exact (hψ_int.const_mul (φ x)).indicator measurableSet_Iic
    have hi1 : IntervalIntegrable (F x) volume a x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
        (hFx_int.mono_set (Ioc_subset_Ioc_right hx.2))
    have hi2 : IntervalIntegrable (F x) volume x b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr
        (hFx_int.mono_set (Ioc_subset_Ioc_left hx.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : ∫ t in a..x, F x t = φ x * ∫ t in a..x, ψ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht; rw [uIoc_of_le hx.1] at ht; simp [F, ht.2]
    have h2 : ∫ t in x..b, F x t = 0 := by
      rw [← intervalIntegral.integral_zero (a := x) (b := b) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht; rw [uIoc_of_le hx.2] at ht; simp [F, not_le.mpr ht.1]
    rw [h1, h2, add_zero]
  have hRHS : ∫ t in a..b, (∫ x in t..b, φ x) * ψ t = ∫ t in a..b, ∫ x in a..b, F x t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have hFt_int : IntegrableOn (fun x ↦ F x t) (Ioc a b) volume := by
      have hEq : (fun x ↦ F x t) = (Ici t).indicator (fun x ↦ φ x * ψ t) := by
        ext x; simp [F, Set.indicator_apply]
      rw [hEq]; exact (hφ_int.mul_const (ψ t)).indicator measurableSet_Ici
    have hi1 : IntervalIntegrable (fun x ↦ F x t) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hFt_int.mono_set (Ioc_subset_Ioc_right ht.2))
    have hi2 : IntervalIntegrable (fun x ↦ F x t) volume t b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
        (hFt_int.mono_set (Ioc_subset_Ioc_left ht.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : ∫ x in a..t, F x t = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := t) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne t] with x hxt hx
      rw [uIoc_of_le ht.1] at hx; simp [F, not_le.mpr (lt_of_le_of_ne hx.2 hxt)]
    have h2 : ∫ x in t..b, F x t = (∫ x in t..b, φ x) * ψ t := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx; rw [uIoc_of_le ht.2] at hx; simp [F, hx.1.le]
    rw [h1, zero_add, h2]
  exact hLHS.trans (hswap.trans hRHS.symm)

private def neumannKernel (k x t : ℝ) : ℝ :=
  Real.exp (-k * |x - t|) + Real.exp (-k * (x + t))

private lemma continuous_neumannKernel (k x : ℝ) : Continuous (neumannKernel k x) := by
  unfold neumannKernel; fun_prop

private lemma neumannKernel_nonneg (k x t : ℝ) : 0 ≤ neumannKernel k x t :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private lemma neumannKernel_symm (k x t : ℝ) : neumannKernel k x t = neumannKernel k t x := by
  simp only [neumannKernel, abs_sub_comm, add_comm]

private lemma neumannKernel_le_two {k x t : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    neumannKernel k x t ≤ 2 := by
  have h1 : Real.exp (-k * |x - t|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (abs_nonneg _))
  have h2 : Real.exp (-k * (x + t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (add_nonneg hx ht))
  dsimp only [neumannKernel]
  linarith

private lemma neumannKernel_le_exp_bound {k x t : ℝ} (hk : 0 ≤ k) :
    neumannKernel k x t ≤ (Real.exp (k * x) + Real.exp (-k * x)) * Real.exp (-k * t) := by
  have h1 : -k * |x - t| ≤ k * x + -k * t := by
    have hsub : t - x ≤ |x - t| := by rw [abs_sub_comm]; exact le_abs_self (t - x)
    nlinarith [mul_le_mul_of_nonneg_left hsub hk]
  calc Real.exp (-k * |x - t|) + Real.exp (-k * (x + t))
      ≤ Real.exp (k * x + -k * t) + Real.exp (-k * x + -k * t) :=
        add_le_add (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr (by ring_nf; rfl))
    _ = (Real.exp (k * x) + Real.exp (-k * x)) * Real.exp (-k * t) := by
        rw [Real.exp_add, Real.exp_add]; ring

private lemma memLp_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    MemLp (fun t : ℝ ↦ Real.exp (-k * t)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have heq : (fun t : ℝ ↦ (Real.exp (-k * t)) ^ 2) = fun t : ℝ ↦ Real.exp (-2 * k * t) := by
    ext t; rw [sq, ← Real.exp_add]; ring_nf
  rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0

private lemma integrableOn_neumannKernel {k x : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t ↦ neumannKernel k x t) (Ioi 0) volume := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hk) 0).const_mul
    (Real.exp (k * x) + Real.exp (-k * x))).mono'
    (continuous_neumannKernel k x).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (neumannKernel_nonneg k x t)]
  exact neumannKernel_le_exp_bound hk.le

private lemma intervalIntegrable_exp_mul_halfLine {α : ℝ} (g : HalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ Real.exp (α * t) * (g : ℝ → ℝ) t) volume a b := by
  have hg_loc : IntervalIntegrable (g : ℝ → ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
      rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp g
    exact (hg_mem.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)) le_rfl)).integrable one_le_two
  exact hg_loc.continuousOn_mul (by fun_prop)

private lemma integrableOn_exp_neg_mul_halfLine {k : ℝ} (hk : 0 < k) (g : HalfLineL2) :
    IntegrableOn (fun t ↦ Real.exp (-k * t) * (g : ℝ → ℝ) t) (Ioi 0) volume :=
  (memLp_exp_neg_mul hk).integrable_mul (by
    simpa only [TauCeti.W1p.coe_halfLineOpens] using Lp.memLp g)

private lemma integral_neumannKernel_eq {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), neumannKernel k x t = 2 * k⁻¹ := by
  have h1 : IntegrableOn (fun t ↦ Real.exp (-k * |x - t|)) (Ioi 0) volume :=
    (integrableOn_neumannKernel hk).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_add_of_nonneg_right (Real.exp_pos _).le)
  have h2 : IntegrableOn (fun t ↦ Real.exp (-k * (x + t))) (Ioi 0) volume := by
    have heq : (fun t ↦ Real.exp (-k * (x + t))) =
        fun t ↦ Real.exp (-k * x) * Real.exp (-k * t) := by
      ext t; rw [← Real.exp_add]; ring_nf
    rw [heq]; exact (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hk) 0).const_mul _
  change ∫ t in Ioi (0 : ℝ), (Real.exp (-k * |x - t|) + Real.exp (-k * (x + t))) = 2 * k⁻¹
  rw [integral_add h1 h2]
  have h1_split : ∫ t in Ioi (0 : ℝ), Real.exp (-k * |x - t|) =
      (∫ t in Ioc 0 x, Real.exp (-k * |x - t|)) + ∫ t in Ioi x, Real.exp (-k * |x - t|) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h1.mono_set Ioc_subset_Ioi_self) (h1.mono_set (Ioi_subset_Ioi hx)),
      Ioc_union_Ioi_eq_Ioi hx]
  have hne : k ≠ 0 := hk.ne'
  have h1a : ∫ t in Ioc 0 x, Real.exp (-k * |x - t|) = k⁻¹ * (1 - Real.exp (-k * x)) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hcongr : ∫ t in (0 : ℝ)..x, Real.exp (-k * |x - t|) =
        Real.exp (-k * x) * ∫ t in (0 : ℝ)..x, Real.exp (k * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2), ← Real.exp_add]; ring_nf
    rw [hcongr, intervalIntegral.integral_comp_mul_left Real.exp hne, integral_exp, mul_zero,
      Real.exp_zero, smul_eq_mul]
    calc Real.exp (-k * x) * (k⁻¹ * (Real.exp (k * x) - 1))
        = k⁻¹ * (Real.exp (-k * x + k * x) - Real.exp (-k * x)) := by
            rw [Real.exp_add]; ring
      _ = k⁻¹ * (1 - Real.exp (-k * x)) := by
            rw [neg_mul, neg_add_cancel, Real.exp_zero]
  have h1b : ∫ t in Ioi x, Real.exp (-k * |x - t|) = k⁻¹ := by
    have hcongr : ∫ t in Ioi x, Real.exp (-k * |x - t|) =
        Real.exp (k * x) * ∫ t in Ioi x, Real.exp (-k * t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [abs_of_neg (sub_neg.mpr ht), ← Real.exp_add]; ring_nf
    rw [hcongr, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr hk) x]
    calc Real.exp (k * x) * (-Real.exp (-k * x) / (-k))
        = Real.exp (k * x + -k * x) / k := by rw [Real.exp_add]; ring
      _ = k⁻¹ := by rw [neg_mul, add_neg_cancel, Real.exp_zero, one_div]
  have h2_val : ∫ t in Ioi (0 : ℝ), Real.exp (-k * (x + t)) = Real.exp (-k * x) * k⁻¹ := by
    have heq : (fun t ↦ Real.exp (-k * (x + t))) =
        fun t ↦ Real.exp (-k * x) * Real.exp (-k * t) := by
      ext t; rw [← Real.exp_add]; ring_nf
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr hk) 0]
    simp [div_eq_mul_inv]
  rw [h1_split, h1a, h1b, h2_val]; ring

private lemma memLp_of_le_neumannKernelOp {k : ℝ} (hk : 0 < k) (g : HalfLineL2)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) {C : ℝ} (_hC : 0 ≤ C)
    (hf_le : ∀ x, 0 ≤ x →
      |f x| ≤ C * ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t|) :
    MemLp f 2 (volume.restrict (Ioi 0)) := by
  have hg_aesm : AEStronglyMeasurable (fun t ↦ |(g : ℝ → ℝ) t|) (volume.restrict (Ioi 0)) :=
    (Lp.aestronglyMeasurable g).norm
  have hg_mem : MemLp (fun t ↦ |(g : ℝ → ℝ) t|) 2 (volume.restrict (Ioi 0)) := by
    rw [← TauCeti.W1p.coe_halfLineOpens]; exact (Lp.memLp g).norm
  have hg_sq_int : IntegrableOn (fun t ↦ |(g : ℝ → ℝ) t| ^ 2) (Ioi 0) volume :=
    (memLp_two_iff_integrable_sq hg_aesm).mp hg_mem
  have hf_aesm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq hf_aesm]
  refine ⟨hf_aesm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hpoint : ∀ᵐ x ∂μ₀, ‖f x ^ 2‖ₑ ≤ ENNReal.ofReal (C ^ 2 * (2 * k⁻¹)) *
      ∫⁻ t, ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) ∂μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hK_sq : (∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t|) ^ 2 ≤
        (2 * k⁻¹) * ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2 := by
      let f₁ : ℝ → ℝ := fun t ↦ Real.sqrt (neumannKernel k x t)
      let f₂ : ℝ → ℝ := fun t ↦ Real.sqrt (neumannKernel k x t) * |(g : ℝ → ℝ) t|
      have hf₁_cont : Continuous f₁ := (continuous_neumannKernel k x).sqrt
      have hf₁_lp : MemLp f₁ 2 μ₀ := by
        rw [memLp_two_iff_integrable_sq hf₁_cont.aestronglyMeasurable]
        exact (integrableOn_neumannKernel hk).congr_fun
          (fun t _ ↦ (Real.sq_sqrt (neumannKernel_nonneg k x t)).symm) measurableSet_Ioi
      have hf₂_lp : MemLp f₂ 2 μ₀ := by
        refine (hg_mem.const_mul (Real.sqrt 2)).of_le
          (hf₁_cont.aestronglyMeasurable.mul hg_aesm) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (neumannKernel_le_two hk.le hx0 (mem_Ioi.mp ht).le)) (abs_nonneg _)
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf₁_lp hf₂_lp
      have hprod_eq : ∫ t, f₁ t * f₂ t ∂μ₀ =
          ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only [f₁, f₂]; rw [← mul_assoc, Real.mul_self_sqrt (neumannKernel_nonneg k x t)])
      have hf₁_eq : ∫ t, f₁ t ^ 2 ∂μ₀ = 2 * k⁻¹ := by
        rw [← integral_neumannKernel_eq hk hx0]
        exact integral_congr_ae (Eventually.of_forall fun t ↦
          Real.sq_sqrt (neumannKernel_nonneg k x t))
      have hf₂_eq : ∫ t, f₂ t ^ 2 ∂μ₀ =
          ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only [f₂]; rw [mul_pow, Real.sq_sqrt (neumannKernel_nonneg k x t)])
      rwa [hprod_eq, hf₁_eq, hf₂_eq] at hcs
    have hint_Ksq : Integrable (fun t ↦ neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) μ₀ := by
      refine (hg_sq_int.const_mul 2).mono'
        ((continuous_neumannKernel k x).aestronglyMeasurable.mul (hg_aesm.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (neumannKernel_nonneg _ _ _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (neumannKernel_le_two hk.le hx0 (mem_Ioi.mp ht).le) (sq_nonneg _)
    have hfx_sq : f x ^ 2 ≤ C ^ 2 * (2 * k⁻¹) *
        ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2 := by
      calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
        _ ≤ (C * ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hf_le x hx0) 2
        _ ≤ C ^ 2 * ((2 * k⁻¹) *
              ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hK_sq (sq_nonneg C)
        _ = _ := by ring
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    calc ENNReal.ofReal (f x ^ 2)
        ≤ ENNReal.ofReal (C ^ 2 * (2 * k⁻¹) *
            ∫ t, neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2 ∂μ₀) :=
          ENNReal.ofReal_le_ofReal hfx_sq
      _ = ENNReal.ofReal (C ^ 2 * (2 * k⁻¹)) *
            ∫⁻ t, ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) ∂μ₀ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg C) (by positivity)),
            ofReal_integral_eq_lintegral_ofReal hint_Ksq
              (Eventually.of_forall fun t ↦ mul_nonneg (neumannKernel_nonneg _ _ _) (sq_nonneg _))]
  have hg_meas : Measurable (g : ℝ → ℝ) := (Lp.stronglyMeasurable g).measurable
  have hF_meas : Measurable (Function.uncurry fun x t : ℝ ↦
      ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2)) := by
    change Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((Real.exp (-k * |p.1 - p.2|) + Real.exp (-k * (p.1 + p.2))) *
        |(g : ℝ → ℝ) p.2| ^ 2)
    fun_prop
  have hRHS : (∫⁻ t, ∫⁻ x, ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) ∂μ₀ ∂μ₀) =
      ENNReal.ofReal (2 * k⁻¹) * ∫⁻ t, ENNReal.ofReal (|(g : ℝ → ℝ) t| ^ 2) ∂μ₀ := by
    rw [← lintegral_const_mul _ (by fun_prop : Measurable fun t ↦
      ENNReal.ofReal (|(g : ℝ → ℝ) t| ^ 2))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have heq : (fun x ↦ ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2)) =
        fun x ↦ ENNReal.ofReal (|(g : ℝ → ℝ) t| ^ 2) * ENNReal.ofReal (neumannKernel k t x) := by
      ext x; rw [neumannKernel_symm, mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
    have hk_meas : Measurable fun x ↦ ENNReal.ofReal (neumannKernel k t x) :=
      (continuous_neumannKernel k t).measurable.ennreal_ofReal
    rw [heq, lintegral_const_mul _ hk_meas,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_neumannKernel hk)
        (Eventually.of_forall fun _ ↦ neumannKernel_nonneg _ _ _),
      integral_neumannKernel_eq hk (mem_Ioi.mp ht).le, mul_comm]
  have hlt_g : ∫⁻ t, ENNReal.ofReal (|(g : ℝ → ℝ) t| ^ 2) ∂μ₀ < ⊤ := by
    have hfin := hg_sq_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using hfin
  calc ∫⁻ x, ‖f x ^ 2‖ₑ ∂μ₀
      ≤ ∫⁻ x, ENNReal.ofReal (C ^ 2 * (2 * k⁻¹)) *
          ∫⁻ t, ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) ∂μ₀ ∂μ₀ :=
        lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (C ^ 2 * (2 * k⁻¹)) *
          ∫⁻ x, ∫⁻ t, ENNReal.ofReal (neumannKernel k x t * |(g : ℝ → ℝ) t| ^ 2) ∂μ₀ ∂μ₀ :=
        lintegral_const_mul _ (hF_meas.lintegral_prod_right')
    _ = ENNReal.ofReal (C ^ 2 * (2 * k⁻¹)) *
          (ENNReal.ofReal (2 * k⁻¹) * ∫⁻ t, ENNReal.ofReal (|(g : ℝ → ℝ) t| ^ 2) ∂μ₀) := by
        rw [lintegral_lintegral_swap hF_meas.aemeasurable, hRHS]
    _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_g)

private def expPrimitive (α C s : ℝ) (g : HalfLineL2) (x : ℝ) : ℝ :=
  Real.exp (-α * x) * (C + s * ∫ t in (0 : ℝ)..x, Real.exp (α * t) * (g : ℝ → ℝ) t)

private lemma continuousOn_expPrimitive (α C s : ℝ) (g : HalfLineL2) :
    ContinuousOn (expPrimitive α C s g) (Ici 0) := fun x hx ↦ by
  have hR : (0 : ℝ) < x + 1 := by linarith [mem_Ici.mp hx]
  have hi : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, Real.exp (α * t) * (g : ℝ → ℝ) t)
      (Icc 0 (x + 1)) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_exp_mul_halfLine g le_rfl hR.le (α := α))
      (show (0 : ℝ) ∈ [[0, x + 1]] by rw [uIcc_of_le hR.le]; exact ⟨le_rfl, hR.le⟩)
    rwa [uIcc_of_le hR.le] at h
  have hc_sub : ContinuousOn (expPrimitive α C s g) (Icc 0 (x + 1)) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add (continuousOn_const.mul hi))
  exact (hc_sub x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one x)))
      fun _ ht ↦ ⟨ht.1, ht.2.le⟩)

private lemma expPrimitive_sub_eq (α C s : ℝ) (g : HalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    expPrimitive α C s g b - expPrimitive α C s g a =
      ∫ x in a..b, (-α * expPrimitive α C s g x + s * (g : ℝ → ℝ) x) := by
  have hint_g : IntervalIntegrable (g : ℝ → ℝ) volume a b := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      intervalIntegrable_exp_mul_halfLine (α := 0) g ha hab
  have hint_ep : IntervalIntegrable (fun x ↦ -α * expPrimitive α C s g x) volume a b :=
    (((continuousOn_expPrimitive α C s g).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).const_mul (-α)).intervalIntegrable_of_Icc
      hab
  rw [intervalIntegral.integral_add hint_ep (hint_g.const_mul s)]
  let Ja := C + s * ∫ t in (0 : ℝ)..a, Real.exp (α * t) * (g : ℝ → ℝ) t
  have hcongr : ∀ x ∈ uIcc a b, -α * expPrimitive α C s g x =
      (-α * Real.exp (-α * x)) * Ja +
        ((-α * s) * Real.exp (-α * x)) * ∫ t in a..x, Real.exp (α * t) * (g : ℝ → ℝ) t :=
    fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_halfLine (α := α) g le_rfl ha)
        (intervalIntegrable_exp_mul_halfLine (α := α) g ha hx.1)
      dsimp only [expPrimitive, Ja]; rw [← hsplit]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hi1 : IntervalIntegrable (fun x ↦ (-α * Real.exp (-α * x)) * Ja) volume a b :=
    ((by fun_prop : Continuous fun x ↦ -α * Real.exp (-α * x)).intervalIntegrable a b).mul_const _
  have hi2 : IntervalIntegrable
      (fun x ↦ ((-α * s) * Real.exp (-α * x)) * ∫ t in a..x, Real.exp (α * t) * (g : ℝ → ℝ) t)
      volume a b := by
    have hprim : ContinuousOn (fun x ↦ ∫ t in a..x, Real.exp (α * t) * (g : ℝ → ℝ) t)
        (Icc a b) := by
      have h := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_exp_mul_halfLine (α := α) g ha hab)
        (show a ∈ [[a, b]] by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
      rwa [uIcc_of_le hab] at h
    exact ((Continuous.continuousOn (by fun_prop)).mul hprim).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
  have hexp_ftc : ∫ x in a..b, -α * Real.exp (-α * x) = Real.exp (-α * b) - Real.exp (-α * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x ↦ -α * Real.exp (-α * x))
      (fun x _ ↦ by convert ((hasDerivAt_id' x).const_mul (-α)).exp using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) a b)
  have hfub := intervalIntegral_mul_primitive_left hab
    (φ := fun x ↦ (-α * s) * Real.exp (-α * x)) (ψ := fun t ↦ Real.exp (α * t) * (g : ℝ → ℝ) t)
    (Continuous.continuousOn (by fun_prop)) (intervalIntegrable_exp_mul_halfLine (α := α) g ha hab)
  have hfub_eq : ∫ t in a..b, (∫ x in t..b, (-α * s) * Real.exp (-α * x)) *
        (Real.exp (α * t) * (g : ℝ → ℝ) t) =
      s * Real.exp (-α * b) * (∫ t in a..b, Real.exp (α * t) * (g : ℝ → ℝ) t) -
        s * (∫ t in a..b, (g : ℝ → ℝ) t) := by
    have h1 : ∀ t ∈ uIcc a b, (∫ x in t..b, (-α * s) * Real.exp (-α * x)) *
          (Real.exp (α * t) * (g : ℝ → ℝ) t) =
        s * Real.exp (-α * b) * (Real.exp (α * t) * (g : ℝ → ℝ) t) - s * (g : ℝ → ℝ) t :=
      fun t _ ↦ by
        have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := b)
          (f' := fun x ↦ s * (-α * Real.exp (-α * x)))
          (fun x _ ↦ by
            convert (((hasDerivAt_id' x).const_mul (-α)).exp).const_mul s using 1; ring)
          (Continuous.intervalIntegrable (by fun_prop) t b)
        rw [show (fun x ↦ (-α * s) * Real.exp (-α * x)) = fun x ↦ s * (-α * Real.exp (-α * x)) by
          ext x; ring, he, sub_mul, mul_assoc s, mul_assoc s, ← mul_assoc (Real.exp (-α * t)),
          ← Real.exp_add, neg_mul α t, neg_add_cancel, Real.exp_zero, one_mul]
    rw [intervalIntegral.integral_congr h1,
      intervalIntegral.integral_sub
        ((intervalIntegrable_exp_mul_halfLine (α := α) g ha hab).const_mul _) (hint_g.const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hexp_ftc, hfub, hfub_eq, intervalIntegral.integral_const_mul]
  have hsplit_ab := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_mul_halfLine (α := α) g le_rfl ha)
    (intervalIntegrable_exp_mul_halfLine (α := α) g ha hab)
  dsimp only [expPrimitive, Ja]; rw [← hsplit_ab]; ring

private def neumannC0 (k : ℝ) (g : HalfLineL2) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-k * t) * (g : ℝ → ℝ) t

private def neumannSolFun (k : ℝ) (g : HalfLineL2) (x : ℝ) : ℝ :=
  (2 * k)⁻¹ * (expPrimitive k 0 1 g x + expPrimitive (-k) (neumannC0 k g) (-1) g x +
    expPrimitive k (neumannC0 k g) 0 g x)

private def neumannDerivFun (k : ℝ) (g : HalfLineL2) (x : ℝ) : ℝ :=
  2⁻¹ * (-expPrimitive k 0 1 g x + expPrimitive (-k) (neumannC0 k g) (-1) g x -
    expPrimitive k (neumannC0 k g) 0 g x)

private lemma neumannSolFun_continuousOn (k : ℝ) (g : HalfLineL2) :
    ContinuousOn (neumannSolFun k g) (Ici 0) :=
  continuousOn_const.mul (((continuousOn_expPrimitive k 0 1 g).add
    (continuousOn_expPrimitive (-k) (neumannC0 k g) (-1) g)).add
      (continuousOn_expPrimitive k (neumannC0 k g) 0 g))

private lemma neumannDerivFun_continuousOn (k : ℝ) (g : HalfLineL2) :
    ContinuousOn (neumannDerivFun k g) (Ici 0) :=
  continuousOn_const.mul (((continuousOn_expPrimitive k 0 1 g).neg.add
    (continuousOn_expPrimitive (-k) (neumannC0 k g) (-1) g)).sub
      (continuousOn_expPrimitive k (neumannC0 k g) 0 g))

private lemma neumannExpPrimitive_abs_le {k : ℝ} (hk : 0 < k) (g : HalfLineL2)
    {x : ℝ} (hx : 0 ≤ x) :
    |expPrimitive k 0 1 g x| + |expPrimitive (-k) (neumannC0 k g) (-1) g x| +
        |expPrimitive k (neumannC0 k g) 0 g x| ≤
      ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| := by
  have hint_g : IntegrableOn (fun t ↦ Real.exp (-k * t) * |(g : ℝ → ℝ) t|) (Ioi 0) volume := by
    have heq : (fun t ↦ Real.exp (-k * t) * |(g : ℝ → ℝ) t|) =
        fun t ↦ |Real.exp (-k * t) * (g : ℝ → ℝ) t| := by
      ext t; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [heq]; exact (integrableOn_exp_neg_mul_halfLine hk g).abs
  have hint12 : IntegrableOn (fun t ↦ Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t|)
      (Ioi 0) volume := by
    refine (hint_g.const_mul (Real.exp (k * x))).mono'
      ((by fun_prop : Continuous fun t ↦ Real.exp (-k * |x - t|)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g).norm) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have hsub : t - x ≤ |x - t| := by rw [abs_sub_comm]; exact le_abs_self _
    have hexp : Real.exp (-k * |x - t|) ≤ Real.exp (k * x) * Real.exp (-k * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsub hk.le])
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
  have hint3 : IntegrableOn (fun t ↦ Real.exp (-k * (x + t)) * |(g : ℝ → ℝ) t|)
      (Ioi 0) volume := by
    have heq : (fun t ↦ Real.exp (-k * (x + t)) * |(g : ℝ → ℝ) t|) =
        fun t ↦ Real.exp (-k * x) * (Real.exp (-k * t) * |(g : ℝ → ℝ) t|) := by
      ext t; rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rw [heq]; exact hint_g.const_mul _
  have hv1 : |expPrimitive k 0 1 g x| ≤
      ∫ t in Ioc 0 x, Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t| := by
    dsimp only [expPrimitive]
    rw [zero_add, one_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      intervalIntegral.integral_of_le hx]
    calc Real.exp (-k * x) * |∫ t in Ioc 0 x, Real.exp (k * t) * (g : ℝ → ℝ) t|
        ≤ Real.exp (-k * x) * ∫ t in Ioc 0 x, |Real.exp (k * t) * (g : ℝ → ℝ) t| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ = ∫ t in Ioc 0 x, Real.exp (-k * x) * |Real.exp (k * t) * (g : ℝ → ℝ) t| :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ = ∫ t in Ioc 0 x, Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t| := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr ht.2),
            ← mul_assoc, ← Real.exp_add]; ring_nf
  have hv2 : |expPrimitive (-k) (neumannC0 k g) (-1) g x| ≤
      ∫ t in Ioi x, Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t| := by
    have hfull := integrableOn_exp_neg_mul_halfLine hk g
    have hsplit : (∫ t in Ioc 0 x, Real.exp (-k * t) * (g : ℝ → ℝ) t) +
        ∫ t in Ioi x, Real.exp (-k * t) * (g : ℝ → ℝ) t = neumannC0 k g := by
      dsimp only [neumannC0]
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hfull.mono_set Ioc_subset_Ioi_self) (hfull.mono_set (Ioi_subset_Ioi hx)),
        Ioc_union_Ioi_eq_Ioi hx]
    have hsub : neumannC0 k g - ∫ t in (0 : ℝ)..x, Real.exp (-k * t) * (g : ℝ → ℝ) t =
        ∫ t in Ioi x, Real.exp (-k * t) * (g : ℝ → ℝ) t := by
      rw [intervalIntegral.integral_of_le hx, ← hsplit]; ring
    have heq : expPrimitive (-k) (neumannC0 k g) (-1) g x =
        Real.exp (k * x) * ∫ t in Ioi x, Real.exp (-k * t) * (g : ℝ → ℝ) t := by
      dsimp only [expPrimitive]
      rw [neg_neg, neg_one_mul, ← sub_eq_add_neg, hsub]
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (k * x) * |∫ t in Ioi x, Real.exp (-k * t) * (g : ℝ → ℝ) t|
        ≤ Real.exp (k * x) * ∫ t in Ioi x, |Real.exp (-k * t) * (g : ℝ → ℝ) t| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ = ∫ t in Ioi x, Real.exp (k * x) * |Real.exp (-k * t) * (g : ℝ → ℝ) t| :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ = ∫ t in Ioi x, Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_neg (sub_neg.mpr ht),
            ← mul_assoc, ← Real.exp_add]; ring_nf
  have hv3 : |expPrimitive k (neumannC0 k g) 0 g x| ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-k * (x + t)) * |(g : ℝ → ℝ) t| := by
    dsimp only [expPrimitive, neumannC0]
    rw [zero_mul, add_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-k * x) * |∫ t in Ioi (0 : ℝ), Real.exp (-k * t) * (g : ℝ → ℝ) t|
        ≤ Real.exp (-k * x) * ∫ t in Ioi (0 : ℝ), |Real.exp (-k * t) * (g : ℝ → ℝ) t| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-k * x) * |Real.exp (-k * t) * (g : ℝ → ℝ) t| :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-k * (x + t)) * |(g : ℝ → ℝ) t| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]; ring_nf
  have hv12 : (∫ t in Ioc 0 x, Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t|) +
      ∫ t in Ioi x, Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t| =
      ∫ t in Ioi (0 : ℝ), Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t| := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint12.mono_set Ioc_subset_Ioi_self) (hint12.mono_set (Ioi_subset_Ioi hx)),
      Ioc_union_Ioi_eq_Ioi hx]
  calc _ ≤ (∫ t in Ioi (0 : ℝ), Real.exp (-k * |x - t|) * |(g : ℝ → ℝ) t|) +
          ∫ t in Ioi (0 : ℝ), Real.exp (-k * (x + t)) * |(g : ℝ → ℝ) t| := by
        linarith [hv1, hv2, hv3, hv12]
    _ = ∫ t in Ioi (0 : ℝ), neumannKernel k x t * |(g : ℝ → ℝ) t| := by
        rw [← integral_add hint12 hint3]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [neumannKernel]; ring

private lemma neumannSolFun_memLp {k : ℝ} (hk : 0 < k) (g : HalfLineL2) :
    MemLp (neumannSolFun k g) 2 (volume.restrict (Ioi 0)) :=
  memLp_of_le_neumannKernelOp hk g (neumannSolFun_continuousOn k g)
    (C := (2 * k)⁻¹) (by positivity) fun x hx ↦ by
    dsimp only [neumannSolFun]; rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_add_le _ _).trans (by
      linarith [abs_add_le (expPrimitive k 0 1 g x) (expPrimitive (-k) (neumannC0 k g) (-1) g x),
        neumannExpPrimitive_abs_le hk g hx])

private lemma neumannDerivFun_memLp {k : ℝ} (hk : 0 < k) (g : HalfLineL2) :
    MemLp (neumannDerivFun k g) 2 (volume.restrict (Ioi 0)) :=
  memLp_of_le_neumannKernelOp hk g (neumannDerivFun_continuousOn k g)
    (C := (2 : ℝ)⁻¹) (by norm_num) fun x hx ↦ by
    dsimp only [neumannDerivFun]; rw [abs_mul, abs_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (abs_sub _ _).trans (by
      linarith [abs_add_le (-expPrimitive k 0 1 g x) (expPrimitive (-k) (neumannC0 k g) (-1) g x),
        abs_neg (expPrimitive k 0 1 g x), neumannExpPrimitive_abs_le hk g hx])

private lemma neumannSecondDeriv_memLp {k : ℝ} (hk : 0 < k) (g : HalfLineL2) :
    MemLp (fun x ↦ k ^ 2 * neumannSolFun k g x - (g : ℝ → ℝ) x) 2 (volume.restrict (Ioi 0)) :=
  ((neumannSolFun_memLp hk g).const_mul (k ^ 2)).sub
    (by simpa only [TauCeti.W1p.coe_halfLineOpens] using Lp.memLp g)

private lemma neumannSolFun_ftc {k : ℝ} (hk : 0 < k) (g : HalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    neumannSolFun k g b - neumannSolFun k g a = ∫ x in a..b, neumannDerivFun k g x := by
  have hint_g : IntervalIntegrable (g : ℝ → ℝ) volume a b := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      intervalIntegrable_exp_mul_halfLine (α := 0) g ha hab
  have hi (α C s : ℝ) : IntervalIntegrable
      (fun x ↦ -α * expPrimitive α C s g x + s * (g : ℝ → ℝ) x) volume a b :=
    ((((continuousOn_expPrimitive α C s g).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).const_mul (-α)).intervalIntegrable_of_Icc
      hab).add (hint_g.const_mul s)
  dsimp only [neumannSolFun]
  rw [← mul_sub, show expPrimitive k 0 1 g b + expPrimitive (-k) (neumannC0 k g) (-1) g b +
      expPrimitive k (neumannC0 k g) 0 g b -
      (expPrimitive k 0 1 g a + expPrimitive (-k) (neumannC0 k g) (-1) g a +
        expPrimitive k (neumannC0 k g) 0 g a) =
      (expPrimitive k 0 1 g b - expPrimitive k 0 1 g a) +
      (expPrimitive (-k) (neumannC0 k g) (-1) g b - expPrimitive (-k) (neumannC0 k g) (-1) g a) +
      (expPrimitive k (neumannC0 k g) 0 g b - expPrimitive k (neumannC0 k g) 0 g a) by ring,
    expPrimitive_sub_eq k 0 1 g ha hab,
    expPrimitive_sub_eq (-k) (neumannC0 k g) (-1) g ha hab,
    expPrimitive_sub_eq k (neumannC0 k g) 0 g ha hab,
    ← intervalIntegral.integral_add (hi k 0 1) (hi (-k) (neumannC0 k g) (-1)),
    ← intervalIntegral.integral_add ((hi k 0 1).add (hi (-k) (neumannC0 k g) (-1)))
      (hi k (neumannC0 k g) 0),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [neumannDerivFun]; have hne : k ≠ 0 := hk.ne'; field_simp [hne]; ring

private lemma neumannDerivFun_ftc {k : ℝ} (hk : 0 < k) (g : HalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    neumannDerivFun k g b - neumannDerivFun k g a =
      ∫ x in a..b, (k ^ 2 * neumannSolFun k g x - (g : ℝ → ℝ) x) := by
  have hint_g : IntervalIntegrable (g : ℝ → ℝ) volume a b := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      intervalIntegrable_exp_mul_halfLine (α := 0) g ha hab
  have hi (α C s : ℝ) : IntervalIntegrable
      (fun x ↦ -α * expPrimitive α C s g x + s * (g : ℝ → ℝ) x) volume a b :=
    ((((continuousOn_expPrimitive α C s g).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).const_mul (-α)).intervalIntegrable_of_Icc
      hab).add (hint_g.const_mul s)
  have hi_neg : IntervalIntegrable
      (fun x ↦ -(-k * expPrimitive k 0 1 g x + 1 * (g : ℝ → ℝ) x)) volume a b := (hi k 0 1).neg
  dsimp only [neumannDerivFun]
  rw [← mul_sub, show -expPrimitive k 0 1 g b + expPrimitive (-k) (neumannC0 k g) (-1) g b -
      expPrimitive k (neumannC0 k g) 0 g b -
      (-expPrimitive k 0 1 g a + expPrimitive (-k) (neumannC0 k g) (-1) g a -
        expPrimitive k (neumannC0 k g) 0 g a) =
      -(expPrimitive k 0 1 g b - expPrimitive k 0 1 g a) +
      (expPrimitive (-k) (neumannC0 k g) (-1) g b - expPrimitive (-k) (neumannC0 k g) (-1) g a) -
      (expPrimitive k (neumannC0 k g) 0 g b - expPrimitive k (neumannC0 k g) 0 g a) by ring,
    expPrimitive_sub_eq k 0 1 g ha hab,
    expPrimitive_sub_eq (-k) (neumannC0 k g) (-1) g ha hab,
    expPrimitive_sub_eq k (neumannC0 k g) 0 g ha hab,
    ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add hi_neg (hi (-k) (neumannC0 k g) (-1)),
    ← intervalIntegral.integral_sub (hi_neg.add (hi (-k) (neumannC0 k g) (-1)))
      (hi k (neumannC0 k g) 0),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [neumannSolFun]; have hne : k ≠ 0 := hk.ne'; field_simp [hne]; ring

/-- Explicit `H²(0, ∞)` solution to `-u'' + k² u = g` with homogeneous Neumann boundary condition
`u'(0) = 0`, for `k > 0` and `g ∈ L²(0, ∞)`. -/
def halfLineNeumannSol (k : ℝ) (hk : 0 < k) (g : HalfLineL2) : HalfLineH2 :=
  ofHalfLineH2ContDiff (neumannSolFun_continuousOn k g) (neumannDerivFun_continuousOn k g)
    (neumannSolFun_memLp hk g) (neumannDerivFun_memLp hk g) (neumannSecondDeriv_memLp hk g)
    (fun _ _ ha hab ↦ neumannSolFun_ftc hk g ha hab)
    (fun _ _ ha hab ↦ neumannDerivFun_ftc hk g ha hab)

/-- Pointwise evaluation `(halfLineNeumannSol k hk g) x = neumannSolFun k g x` for `x ≥ 0`. -/
private theorem halfLineH2Val_halfLineNeumannSol (k : ℝ) (hk : 0 < k) (g : HalfLineL2)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (halfLineNeumannSol k hk g) x = neumannSolFun k g x := by
  rw [halfLineNeumannSol, TauCeti.Wkp.halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx]

/-- Boundary value `(halfLineNeumannSol k hk g)(0+) = k⁻¹ ∫₀^∞ e^{-kt} g(t) dt`. -/
theorem halfLineH2Val_halfLineNeumannSol_zero (k : ℝ) (hk : 0 < k) (g : HalfLineL2) :
    halfLineH2Val (halfLineNeumannSol k hk g) 0 =
      k⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-k * t) * (g : ℝ → ℝ) t := by
  rw [halfLineH2Val_halfLineNeumannSol k hk g le_rfl]
  dsimp only [neumannSolFun, expPrimitive, neumannC0]
  simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_same, add_zero, zero_add]
  have hne : k ≠ 0 := hk.ne'; field_simp [hne]; ring

/-- Homogeneous Neumann trace `(halfLineNeumannSol k hk g)'(0+) = 0`. -/
theorem halfLineH2Deriv_halfLineNeumannSol_zero (k : ℝ) (hk : 0 < k) (g : HalfLineL2) :
    halfLineH2Deriv (halfLineNeumannSol k hk g) 0 = 0 := by
  rw [halfLineNeumannSol, TauCeti.Wkp.halfLineH2Deriv_ofHalfLineH2ContDiff _ _ _ _ _ _ _ le_rfl]
  dsimp only [neumannDerivFun, expPrimitive, neumannC0]
  simp

/-- Strong ODE equation `u'' = k² u - g` a.e. on `(0, ∞)` for `u = halfLineNeumannSol k hk g`. -/
theorem halfLineNeumannSol_ode (k : ℝ) (hk : 0 < k) (g : HalfLineL2) :
    halfLineH2SecondDeriv (halfLineNeumannSol k hk g) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ k ^ 2 * halfLineH2Val (halfLineNeumannSol k hk g) x - (g : ℝ → ℝ) x := by
  have h2 := TauCeti.Wkp.halfLineH2SecondDeriv_ofHalfLineH2ContDiff_ae
    (neumannSolFun_continuousOn k g) (neumannDerivFun_continuousOn k g)
    (neumannSolFun_memLp hk g) (neumannDerivFun_memLp hk g) (neumannSecondDeriv_memLp hk g)
    (fun _ _ ha hab ↦ neumannSolFun_ftc hk g ha hab)
    (fun _ _ ha hab ↦ neumannDerivFun_ftc hk g ha hab)
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with x hx hxi
  rw [halfLineH2Val_halfLineNeumannSol k hk g (mem_Ioi.mp hxi).le]
  rw [halfLineNeumannSol, hx]

private lemma halfLineNeumannSol_ext_eq {u v : HalfLineH2}
    (h : ∀ x, 0 ≤ x → halfLineH2Val u x = halfLineH2Val v x) : u = v := by
  apply TauCeti.Wkp.ext 2; apply Lp.ext
  rw [← TauCeti.Wkp.value_lowerOrder_one u, ← TauCeti.Wkp.value_lowerOrder_one v,
    ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder, ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder]
  refine (W1p.value_ae_eq_halfLineEval _).trans ?_
  refine EventuallyEq.trans ?_ (W1p.value_ae_eq_halfLineEval _).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact h x (mem_Ioi.mp hx).le

private lemma neumannC0_add (k : ℝ) (hk : 0 < k) (g₁ g₂ : HalfLineL2) :
    neumannC0 k (g₁ + g₂) = neumannC0 k g₁ + neumannC0 k g₂ := by
  dsimp only [neumannC0]
  rw [← integral_add (integrableOn_exp_neg_mul_halfLine hk g₁)
    (integrableOn_exp_neg_mul_halfLine hk g₂)]
  refine integral_congr_ae ?_
  filter_upwards [ae_halfLineOpens_iff.mp (Lp.coeFn_add g₁ g₂)] with x hx
  rw [hx, Pi.add_apply, mul_add]

private lemma neumannC0_smul (k r : ℝ) (g : HalfLineL2) :
    neumannC0 k (r • g) = r * neumannC0 k g := by
  dsimp only [neumannC0]
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_halfLineOpens_iff.mp (Lp.coeFn_smul r g)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

private lemma halfLineNeumannSol_add (k : ℝ) (hk : 0 < k) (g₁ g₂ : HalfLineL2) :
    halfLineNeumannSol k hk (g₁ + g₂) =
      halfLineNeumannSol k hk g₁ + halfLineNeumannSol k hk g₂ := by
  refine halfLineNeumannSol_ext_eq fun x hx ↦ ?_
  rw [TauCeti.Wkp.halfLineH2Val_add, halfLineH2Val_halfLineNeumannSol k hk _ hx,
    halfLineH2Val_halfLineNeumannSol k hk _ hx, halfLineH2Val_halfLineNeumannSol k hk _ hx]
  have hint (α : ℝ) :
      ∫ t in (0 : ℝ)..x, Real.exp (α * t) * ((g₁ + g₂ : HalfLineL2) : ℝ → ℝ) t =
        (∫ t in (0 : ℝ)..x, Real.exp (α * t) * (g₁ : ℝ → ℝ) t) +
          ∫ t in (0 : ℝ)..x, Real.exp (α * t) * (g₂ : ℝ → ℝ) t := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_exp_mul_halfLine g₁ le_rfl hx)
      (intervalIntegrable_exp_mul_halfLine g₂ le_rfl hx)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      (ae_halfLineOpens_iff.mp (Lp.coeFn_add g₁ g₂))] with t ht hmem
    rw [uIoc_of_le hx] at hmem
    rw [ht hmem.1, Pi.add_apply, mul_add]
  dsimp only [neumannSolFun, expPrimitive]
  rw [neumannC0_add k hk g₁ g₂, hint k, hint (-k)]; ring

private lemma halfLineNeumannSol_smul (k : ℝ) (hk : 0 < k) (r : ℝ) (g : HalfLineL2) :
    halfLineNeumannSol k hk (r • g) = r • halfLineNeumannSol k hk g := by
  refine halfLineNeumannSol_ext_eq fun x hx ↦ ?_
  rw [TauCeti.Wkp.halfLineH2Val_smul, halfLineH2Val_halfLineNeumannSol k hk _ hx,
    halfLineH2Val_halfLineNeumannSol k hk _ hx]
  have hint (α : ℝ) :
      ∫ t in (0 : ℝ)..x, Real.exp (α * t) * ((r • g : HalfLineL2) : ℝ → ℝ) t =
        r * ∫ t in (0 : ℝ)..x, Real.exp (α * t) * (g : ℝ → ℝ) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      (ae_halfLineOpens_iff.mp (Lp.coeFn_smul r g))] with t ht hmem
    rw [uIoc_of_le hx] at hmem
    rw [ht hmem.1, Pi.smul_apply, smul_eq_mul]; ring
  dsimp only [neumannSolFun, expPrimitive]
  rw [neumannC0_smul k r g, hint k, hint (-k)]; ring

private lemma norm_halfLineNeumannSol_le (k : ℝ) (hk : 0 < k) (g : HalfLineL2) :
    ‖halfLineNeumannSol k hk g‖ ≤ (k⁻¹ ^ 2 + k⁻¹ + 2) * ‖g‖ := by
  let u := halfLineNeumannSol k hk g
  let u0 := halfLineH2ValueL u
  let u1 := TauCeti.Wkp.halfLineH2DerivL u
  let u2 := halfLineH2SecondDerivL u
  have hu2_eq : u2 = (k ^ 2) • u0 - g := by
    apply Lp.ext
    have hsm : ((k ^ 2 • u0 - g : HalfLineL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ k ^ 2 * halfLineH2Val u x - (g : ℝ → ℝ) x := by
      filter_upwards [ae_halfLineOpens_iff.mp (Lp.coeFn_sub (k ^ 2 • u0) g),
        ae_halfLineOpens_iff.mp (Lp.coeFn_smul (k ^ 2) u0),
        TauCeti.Wkp.halfLineH2ValueL_apply u ▸ W1p.value_ae_eq_halfLineEval
          (TauCeti.Wkp.halfLineH2ToH1L u)] with x hsub hsmul hval
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hval]; rfl
    exact ae_halfLineOpens_iff.mpr ((halfLineNeumannSol_ode k hk g).trans hsm.symm)
  have henergy : k ^ 2 * ‖u0‖ ^ 2 + ‖u1‖ ^ 2 = ⟪g, u0⟫_ℝ := by
    have hibp := TauCeti.Wkp.integral_secondDeriv_mul_halfLineEval u (TauCeti.Wkp.halfLineH2ToH1L u)
    rw [halfLineH2Deriv_halfLineNeumannSol_zero k hk g, neg_zero, zero_mul, zero_sub] at hibp
    have hlhs : ∫ x in Ioi (0 : ℝ), halfLineH2SecondDeriv u x *
        halfLineEval (TauCeti.Wkp.halfLineH2ToH1L u) x = k ^ 2 * ‖u0‖ ^ 2 - ⟪g, u0⟫_ℝ := by
      have hu0_mem : MemLp (u0 : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp u0
      have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp g
      rw [← real_inner_self_eq_norm_sq u0, L2.inner_def u0 u0, L2.inner_def g u0,
        setIntegral_halfLineOpens, setIntegral_halfLineOpens]
      simp only [RCLike.inner_apply, conj_trivial]
      have hi1 : IntegrableOn (fun x ↦ k ^ 2 * ((u0 : ℝ → ℝ) x * (u0 : ℝ → ℝ) x))
          (Ioi 0) volume :=
        (hu0_mem.integrable_mul hu0_mem).const_mul (k ^ 2)
      have hi2 : IntegrableOn (fun x ↦ (u0 : ℝ → ℝ) x * (g : ℝ → ℝ) x) (Ioi 0) volume :=
        hu0_mem.integrable_mul hg_mem
      rw [← MeasureTheory.integral_const_mul, ← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [halfLineNeumannSol_ode k hk g,
        TauCeti.Wkp.halfLineH2ValueL_apply u ▸ W1p.value_ae_eq_halfLineEval
          (TauCeti.Wkp.halfLineH2ToH1L u)] with x hode hval
      rw [hode, hval, ← TauCeti.Wkp.halfLineH2Val_def]
      ring
    have hrhs : ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x *
        (W1p.gradient (TauCeti.Wkp.halfLineH2ToH1L u) : ℝ → ℝ) x = ‖u1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq u1, L2.inner_def u1 u1, setIntegral_halfLineOpens]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Wkp.gradient_ae_eq_halfLineH2Deriv u] with x hx
      rw [TauCeti.Wkp.halfLineH2DerivL_apply] at hx
      change halfLineH2Deriv u x * (W1p.gradient (TauCeti.Wkp.halfLineH2ToH1L u) : ℝ → ℝ) x =
        ⟪(TauCeti.Wkp.halfLineH2DerivL u : ℝ → ℝ) x,
          (TauCeti.Wkp.halfLineH2DerivL u : ℝ → ℝ) x⟫_ℝ
      rw [TauCeti.Wkp.halfLineH2DerivL_apply, hx, RCLike.inner_apply, conj_trivial]
    linarith [hibp, hlhs, hrhs]
  have hinner_le : ⟪g, u0⟫_ℝ ≤ ‖g‖ * ‖u0‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm g u0)
  have hu0_le : ‖u0‖ ≤ k⁻¹ ^ 2 * ‖g‖ := by
    by_cases h0 : ‖u0‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖u0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : k ^ 2 * ‖u0‖ ≤ ‖g‖ := by
        have hsq : (k ^ 2 * ‖u0‖) * ‖u0‖ ≤ ‖g‖ * ‖u0‖ := by
          nlinarith [sq_nonneg ‖u1‖]
        exact (mul_le_mul_iff_left₀ hp).mp hsq
      have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
      calc ‖u0‖ = (k ^ 2)⁻¹ * (k ^ 2 * ‖u0‖) := by field_simp [hk.ne']
        _ ≤ (k ^ 2)⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = k⁻¹ ^ 2 * ‖g‖ := by rw [inv_pow]
  have hu1_le : ‖u1‖ ≤ k⁻¹ * ‖g‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have h1 : ‖u1‖ ^ 2 ≤ ‖g‖ * ‖u0‖ := by nlinarith [sq_nonneg ‖u0‖, hk]
    calc ‖u1‖ ^ 2 ≤ ‖g‖ * (k⁻¹ ^ 2 * ‖g‖) :=
          h1.trans (mul_le_mul_of_nonneg_left hu0_le (norm_nonneg _))
      _ = (k⁻¹ * ‖g‖) ^ 2 := by ring
  have hu2_le : ‖u2‖ ≤ 2 * ‖g‖ := by
    rw [hu2_eq]
    calc ‖k ^ 2 • u0 - g‖ ≤ ‖k ^ 2 • u0‖ + ‖g‖ := norm_sub_le _ _
      _ = k ^ 2 * ‖u0‖ + ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg k)]
      _ ≤ k ^ 2 * (k⁻¹ ^ 2 * ‖g‖) + ‖g‖ := by gcongr
      _ = 2 * ‖g‖ := by have hne : k ≠ 0 := hk.ne'; field_simp [hne]; ring
  refine (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp ?_
  rw [TauCeti.Wkp.norm_sq_halfLineH2_eq u]
  have ha := pow_le_pow_left₀ (norm_nonneg _) hu0_le 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) hu1_le 2
  have hc := pow_le_pow_left₀ (norm_nonneg _) hu2_le 2
  nlinarith [sq_nonneg (k⁻¹ ^ 2 * ‖g‖), sq_nonneg (k⁻¹ * ‖g‖), sq_nonneg (2 * ‖g‖),
    mul_nonneg (by positivity : 0 ≤ k⁻¹ ^ 2 * ‖g‖) (by positivity : 0 ≤ k⁻¹ * ‖g‖),
    mul_nonneg (by positivity : 0 ≤ k⁻¹ ^ 2 * ‖g‖) (by positivity : 0 ≤ 2 * ‖g‖),
    mul_nonneg (by positivity : 0 ≤ k⁻¹ * ‖g‖) (by positivity : 0 ≤ 2 * ‖g‖)]

/-- Continuous linear 1D half-line Neumann solution operator `L²(0, ∞) →L[ℝ] H²(0, ∞)`
inverting `-u'' + k² u = g` with `u'(0) = 0`. -/
def halfLineNeumannSolCLM (k : ℝ) (hk : 0 < k) : HalfLineL2 →L[ℝ] HalfLineH2 :=
  LinearMap.mkContinuous
    { toFun := halfLineNeumannSol k hk
      map_add' := halfLineNeumannSol_add k hk
      map_smul' := halfLineNeumannSol_smul k hk }
    (k⁻¹ ^ 2 + k⁻¹ + 2) (norm_halfLineNeumannSol_le k hk)

theorem halfLineNeumannSolCLM_apply (k : ℝ) (hk : 0 < k) (g : HalfLineL2) :
    halfLineNeumannSolCLM k hk g = halfLineNeumannSol k hk g := by
  rw [halfLineNeumannSolCLM, LinearMap.mkContinuous_apply]; rfl

/-- Bounded 1D half-line Neumann resolvent `(-d²/dx² + k²)⁻¹ : L²(0, ∞) →L[ℝ] L²(0, ∞)`. -/
def halfLineNeumannResolventCLM (k : ℝ) (hk : 0 < k) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  halfLineH2ValueL.comp (halfLineNeumannSolCLM k hk)

/-! ### 4. Tricrystal Neumann Resolvent and Self-Adjointness -/

/-- Bounded `H²(Y)` solution operator `(T_∞ + α² I)⁻¹ : L²(Y) →L[ℝ] H²(Y)` for `α > 0`. -/
def tricrystalNeumannResolventH2CLM (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) : TricrystalL2 →L[ℝ] TricrystalH2 where
  toFun f := WithLp.toLp 2 fun j ↦
    halfLineNeumannSolCLM (α / |c j|) (div_pos hα (abs_pos.mpr (hc j))) ((c j ^ 2)⁻¹ • f j)
  map_add' f₁ f₂ := by
    apply WithLp.ofLp_injective 2; funext j
    rw [WithLp.ofLp_toLp, PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, PiLp.add_apply,
      smul_add, map_add]
  map_smul' r f := by
    apply WithLp.ofLp_injective 2; funext j
    rw [RingHom.id_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul 2, Pi.smul_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul 2, Pi.smul_apply, smul_comm, map_smul]
  cont :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (halfLineNeumannSolCLM _ _).continuous.comp
        ((continuous_const_smul _).comp (PiLp.continuous_apply 2 _ j)))

theorem tricrystalNeumannResolventH2CLM_apply (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (f : TricrystalL2) (j : Fin 3) :
    tricrystalNeumannResolventH2CLM c hc α hα f j =
      halfLineNeumannSol (α / |c j|) (div_pos hα (abs_pos.mpr (hc j))) ((c j ^ 2)⁻¹ • f j) := by
  rw [tricrystalNeumannResolventH2CLM]
  change (halfLineNeumannSolCLM (α / |c j|) (div_pos hα (abs_pos.mpr (hc j)))
    ((c j ^ 2)⁻¹ • f j)) = _
  exact halfLineNeumannSolCLM_apply _ _ _

/-- Bounded Neumann resolvent `(T_∞ + α² I)⁻¹ : L²(Y) →L[ℝ] L²(Y)` for `α > 0`. -/
def tricrystalNeumannResolventCLM (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) : TricrystalL2 →L[ℝ] TricrystalL2 :=
  tricrystalH2ToL2CLM.comp (tricrystalNeumannResolventH2CLM c hc α hα)

theorem tricrystalNeumannResolventCLM_apply (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (f : TricrystalL2) :
    tricrystalNeumannResolventCLM c hc α hα f =
      tricrystalH2ToL2CLM (tricrystalNeumannResolventH2CLM c hc α hα f) := by
  rw [tricrystalNeumannResolventCLM]; rfl

private theorem tricrystalNeumannResolventCLM_mem_domain (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (f : TricrystalL2) :
    tricrystalNeumannResolventCLM c hc α hα f ∈ (tricrystalLaplacianNeumann c).domain := by
  rw [tricrystalLaplacianNeumann_domain, mem_tricrystalNeumannDom_iff]
  refine ⟨tricrystalNeumannResolventH2CLM c hc α hα f, fun j ↦ ?_,
    (tricrystalNeumannResolventCLM_apply c hc α hα f).symm⟩
  rw [tricrystalNeumannResolventH2CLM_apply,
    halfLineH2Deriv_halfLineNeumannSol_zero _ (div_pos hα (abs_pos.mpr (hc j))), mul_zero]

private theorem tricrystalNeumannResolventCLM_right_eq (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) (f : TricrystalL2) :
    tricrystalLaplacianNeumann c
        ⟨tricrystalNeumannResolventCLM c hc α hα f,
          tricrystalNeumannResolventCLM_mem_domain c hc α hα f⟩ +
      α ^ 2 • tricrystalNeumannResolventCLM c hc α hα f = f := by
  have hm : tricrystalH2ToL2CLM (tricrystalNeumannResolventH2CLM c hc α hα f) ∈
      (tricrystalLaplacianNeumann c).domain :=
    (tricrystalNeumannResolventCLM_apply c hc α hα f) ▸
      tricrystalNeumannResolventCLM_mem_domain c hc α hα f
  change tricrystalLaplacianNeumann c ⟨tricrystalH2ToL2CLM _, hm⟩ +
    α ^ 2 • tricrystalNeumannResolventCLM c hc α hα f = f
  rw [tricrystalLaplacianNeumann_apply hm]
  ext j : 1
  rw [PiLp.add_apply, PiLp.smul_apply, tricrystalSecondDerivCLM_apply,
    tricrystalNeumannResolventCLM_apply, tricrystalH2ToL2CLM_apply,
    tricrystalNeumannResolventH2CLM_apply]
  apply Lp.ext
  let u := halfLineNeumannSol (α / |c j|) (div_pos hα (abs_pos.mpr (hc j))) ((c j ^ 2)⁻¹ • f j)
  have hode : halfLineH2SecondDeriv u =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (α / |c j|) ^ 2 * halfLineH2Val u x - (((c j ^ 2)⁻¹ • f j : HalfLineL2) : ℝ → ℝ) x :=
    halfLineNeumannSol_ode (α / |c j|) (div_pos hα (abs_pos.mpr (hc j))) ((c j ^ 2)⁻¹ • f j)
  have hc0 : c j ≠ 0 := hc j
  have hc2 : c j ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hval := TauCeti.Wkp.halfLineH2ValueL_apply u ▸
    W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L u)
  filter_upwards [Lp.coeFn_add ((-(c j ^ 2)) • halfLineH2SecondDerivL u)
      (α ^ 2 • halfLineH2ValueL u),
    Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL u),
    Lp.coeFn_smul (α ^ 2) (halfLineH2ValueL u),
    Lp.coeFn_smul ((c j ^ 2)⁻¹) (f j),
    ae_halfLineOpens_iff.mpr hode, ae_halfLineOpens_iff.mpr hval] with
      x hadd hsm1 hsm2 hsm3 hx hxval
  change _ = (f j : ℝ → ℝ) x
  rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change -(c j ^ 2) * halfLineH2SecondDeriv u x +
      α ^ 2 * (halfLineH2ValueL u : ℝ → ℝ) x = (f j : ℝ → ℝ) x
  rw [hx, hxval, ← TauCeti.Wkp.halfLineH2Val_def, hsm3, Pi.smul_apply, smul_eq_mul]
  calc -(c j ^ 2) * ((α / |c j|) ^ 2 * halfLineH2Val u x - (c j ^ 2)⁻¹ * (f j : ℝ → ℝ) x) +
        α ^ 2 * halfLineH2Val u x
      = -(c j ^ 2 * (α ^ 2 / c j ^ 2) * halfLineH2Val u x) +
          c j ^ 2 * ((c j ^ 2)⁻¹ * (f j : ℝ → ℝ) x) + α ^ 2 * halfLineH2Val u x := by
          rw [div_pow, sq_abs]; ring
    _ = (f j : ℝ → ℝ) x := by
          rw [mul_div_cancel₀ _ hc2, mul_inv_cancel_left₀ hc2]; ring

/-- Explicit negative-real resolvent `(T_∞ - (-α²)I)⁻¹ = -(T_∞ + α² I)⁻¹` for `α > 0`. -/
theorem isResolventAt_tricrystalLaplacianNeumann (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (α : ℝ) (hα : 0 < α) :
    LinearPMap.IsResolventAt (tricrystalLaplacianNeumann c) (-(α ^ 2))
      (-tricrystalNeumannResolventCLM c hc α hα) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [neg_apply]
    exact (tricrystalLaplacianNeumann c).domain.neg_mem
      (tricrystalNeumannResolventCLM_mem_domain c hc α hα y)
  · have hm := tricrystalNeumannResolventCLM_mem_domain c hc α hα y
    have hsub : (⟨(-tricrystalNeumannResolventCLM c hc α hα) y,
        (tricrystalLaplacianNeumann c).domain.neg_mem hm⟩ :
        (tricrystalLaplacianNeumann c).domain) =
        -⟨tricrystalNeumannResolventCLM c hc α hα y, hm⟩ := rfl
    rw [hsub, (tricrystalLaplacianNeumann c).map_neg, neg_apply, neg_smul,
      smul_neg, neg_neg, sub_neg_eq_add, add_comm]
    exact tricrystalNeumannResolventCLM_right_eq c hc α hα y
  · let y := -(α ^ 2) • (x : TricrystalL2) - tricrystalLaplacianNeumann c x
    let z : (tricrystalLaplacianNeumann c).domain :=
      ⟨tricrystalNeumannResolventCLM c hc α hα (-y),
        tricrystalNeumannResolventCLM_mem_domain c hc α hα (-y)⟩
    have hdiff : tricrystalLaplacianNeumann c (z - x) + α ^ 2 • ((z : TricrystalL2) - x) = 0 := by
      have hz := tricrystalNeumannResolventCLM_right_eq c hc α hα (-y)
      change tricrystalLaplacianNeumann c z + α ^ 2 • (z : TricrystalL2) = -y at hz
      rw [(tricrystalLaplacianNeumann c).map_sub, smul_sub,
        show tricrystalLaplacianNeumann c z - tricrystalLaplacianNeumann c x +
            (α ^ 2 • (z : TricrystalL2) - α ^ 2 • (x : TricrystalL2)) =
          (tricrystalLaplacianNeumann c z + α ^ 2 • (z : TricrystalL2)) -
            (tricrystalLaplacianNeumann c x + α ^ 2 • (x : TricrystalL2)) by abel, hz]
      dsimp only [y]; rw [neg_smul]; abel
    have hnn :=
      (LinearPMap.isNonnegative_iff_real _).mp (isNonnegative_tricrystalLaplacianNeumann c) (z - x)
    have hinner : ⟪((z - x : (tricrystalLaplacianNeumann c).domain) : TricrystalL2),
        tricrystalLaplacianNeumann c (z - x) + α ^ 2 • ((z : TricrystalL2) - x)⟫_ℝ = 0 := by
      rw [hdiff, inner_zero_right]
    rw [inner_add_right, inner_smul_right, Submodule.coe_sub, real_inner_self_eq_norm_sq] at hinner
    have hnorm0 : ‖(z : TricrystalL2) - x‖ = 0 := by
      have hsq : α ^ 2 * ‖(z : TricrystalL2) - x‖ ^ 2 ≤ 0 := by
        change ⟪((z - x : (tricrystalLaplacianNeumann c).domain) : TricrystalL2),
            tricrystalLaplacianNeumann c (z - x)⟫_ℝ +
          α ^ 2 * ‖(z : TricrystalL2) - x‖ ^ 2 = 0 at hinner
        linarith
      have hsq0 : ‖(z : TricrystalL2) - x‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hsq (sq_pos_of_pos hα)) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hzx : (z : TricrystalL2) = x := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    rw [neg_apply, ← map_neg]
    exact hzx

/-- The uncoupled Neumann operator `T_∞` (`tricrystalLaplacianNeumann c`) is self-adjoint on
`L²(Y)`. -/
theorem isSelfAdjoint_tricrystalLaplacianNeumann (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    IsSelfAdjoint (tricrystalLaplacianNeumann c) := by
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul
    (isFormalAdjoint_tricrystalLaplacianNeumann c) (μ := -1) fun y ↦ ?_
  refine ⟨⟨tricrystalNeumannResolventCLM c hc 1 zero_lt_one y,
    tricrystalNeumannResolventCLM_mem_domain c hc 1 zero_lt_one y⟩, ?_⟩
  change tricrystalLaplacianNeumann c ⟨tricrystalNeumannResolventCLM c hc 1 zero_lt_one y, _⟩ -
      (-1 : ℝ) • tricrystalNeumannResolventCLM c hc 1 zero_lt_one y = y
  simpa only [neg_smul, one_smul, sub_neg_eq_add, one_pow] using
    tricrystalNeumannResolventCLM_right_eq c hc 1 zero_lt_one y

/-- The complexified uncoupled Neumann operator `(T_∞)_ℂ` is self-adjoint on `L²(Y; ℂ)`. -/
theorem isSelfAdjoint_tricrystalLaplacianNeumann_complexifyL2 (c : Fin 3 → ℝ)
    (hc : ∀ j, c j ≠ 0) : IsSelfAdjoint (tricrystalLaplacianNeumann c).complexifyL2 :=
  (LinearPMap.isSelfAdjoint_complexifyL2_iff _).mpr
    (isSelfAdjoint_tricrystalLaplacianNeumann c hc)

end Papers.arxiv_2104_09911

end
