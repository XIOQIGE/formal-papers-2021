module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.KojimaLinearization

import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Implicit `$C^1$` Kojima Branch and Local Uniqueness (`th1`, Part I)

Constructs the locally unique `$C^1$` primal-dual KKT trajectory around `(x*, u*, v*, y*, \mu*,
\lambda*)` under `HasUpperJUC` and a local `$C^2$` perturbation `Ppert` around `\theta_0`, together
with strict complementarity and exact active-set invariance along the branch, as the first half of
Theorem `\label{th1}` in Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `exists_c1_kkt_branch`: implicit-function construction of the `$C^1$` full-KKT trajectory with
  local uniqueness and active-set invariance.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

section KojimaBranch

/-- **Implicit `$C^1$` KKT branch under upper-level JUC**: given `P.HasUpperJUC` at
`(xStar, uStar, vStar, yStar, μStar, lamStar)` and a local `$C^2$` perturbation `Ppert`, there
exists `rU > 0` and a `$C^1$` trajectory `(x, u, v, y, μ, lam)` solving `(Ppert θ).HasFullKKT`
with strict complementarity, constant active sets, and local uniqueness on the `rU`-ball around
`(theta0, ((xStar, uStar, vStar), (yStar, μStar, lamStar)))`. -/
theorem exists_c1_kkt_branch {n m : ℕ} {ιH ιG ιh ιg : Type*} {Θ : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    (Ppert : Θ → ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      ιH ιG ιh ιg)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : ιH → ℝ} {vStar : ιG → ℝ}
    {yStar : EuclideanSpace ℝ (Fin m)} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    {theta0 : Θ} {O1 : Set (EuclideanSpace ℝ (Fin n))} {O2 : Set (EuclideanSpace ℝ (Fin m))}
    {T : Set Θ}
    (hpert : IsLocalC2Perturbation P Ppert xStar yStar theta0 O1 O2 T)
    (hjuc : P.HasUpperJUC xStar uStar vStar yStar μStar lamStar) :
    ∃ rU > (0 : ℝ),
      ∃ x : Θ → EuclideanSpace ℝ (Fin n), ∃ u : Θ → ιH → ℝ, ∃ v : Θ → ιG → ℝ,
      ∃ y : Θ → EuclideanSpace ℝ (Fin m), ∃ μ : Θ → ιh → ℝ, ∃ lam : Θ → ιg → ℝ,
        x theta0 = xStar ∧ u theta0 = uStar ∧ v theta0 = vStar ∧
        y theta0 = yStar ∧ μ theta0 = μStar ∧ lam theta0 = lamStar ∧
        ContinuousAt x theta0 ∧ ContinuousAt u theta0 ∧ ContinuousAt v theta0 ∧
        ContinuousAt y theta0 ∧ ContinuousAt μ theta0 ∧ ContinuousAt lam theta0 ∧
        (∀ᶠ θ in 𝓝 theta0,
          ContDiffAt ℝ 1 x θ ∧ ContDiffAt ℝ 1 u θ ∧ ContDiffAt ℝ 1 v θ ∧
          ContDiffAt ℝ 1 y θ ∧ ContDiffAt ℝ 1 μ θ ∧ ContDiffAt ℝ 1 lam θ) ∧
        (∀ᶠ θ in 𝓝 theta0,
          (Ppert θ).HasFullKKT (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
          (Ppert θ).HasUpperStrictCompl (x θ) (v θ) ∧
          (Ppert θ).HasLowerStrictCompl (x θ) (y θ) (lam θ) ∧
          (Ppert θ).upperActive (x θ) = P.upperActive xStar ∧
          (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar) ∧
        (∀ θ ∈ Metric.ball theta0 rU, ∀ x' u' v' y' μ' lam',
          ((x', u', v'), (y', μ', lam')) ∈
            Metric.ball ((xStar, uStar, vStar), (yStar, μStar, lamStar)) rU →
          (Ppert θ).HasFullKKT x' u' v' y' μ' lam' →
          x' = x θ ∧ u' = u θ ∧ v' = v θ ∧ y' = y θ ∧ μ' = μ θ ∧ lam' = lam θ) := by
  classical
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  let PD := PrimalDual X Y ιH ιG ιh ιg
  rcases hpert with ⟨hO1, hO2, hT, hxO1, hyO2, hthetaT, hP0, hf_on, hh_on, hg_on, hH_on, hG_on⟩
  have hO12T : IsOpen (O1 ×ˢ O2 ×ˢ T) := hO1.prod (hO2.prod hT)
  have hO1T : IsOpen (O1 ×ˢ T) := hO1.prod hT
  have hf_at : ContDiffAt ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).obj p.1 p.2.1)
      (xStar, yStar, theta0) := hf_on.contDiffAt (hO12T.mem_nhds ⟨hxO1, hyO2, hthetaT⟩)
  have hh_at : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y × Θ ↦ (Ppert p.2.2).lowerEq i p.1 p.2.1)
      (xStar, yStar, theta0) := fun i ↦ (hh_on i).contDiffAt (hO12T.mem_nhds ⟨hxO1, hyO2, hthetaT⟩)
  have hg_at : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y × Θ ↦
      (Ppert p.2.2).lowerIneq j p.1 p.2.1) (xStar, yStar, theta0) :=
    fun j ↦ (hg_on j).contDiffAt (hO12T.mem_nhds ⟨hxO1, hyO2, hthetaT⟩)
  have hH_at : ∀ j : ιH, ContDiffAt ℝ 2 (fun p : X × Θ ↦ (Ppert p.2).upperEq j p.1)
      (xStar, theta0) := fun j ↦ (hH_on j).contDiffAt (hO1T.mem_nhds ⟨hxO1, hthetaT⟩)
  have hG_at : ∀ i : ιG, ContDiffAt ℝ 2 (fun p : X × Θ ↦ (Ppert p.2).upperIneq i p.1)
      (xStar, theta0) := fun i ↦ (hG_on i).contDiffAt (hO1T.mem_nhds ⟨hxO1, hthetaT⟩)
  have hf0 : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar) := by
    have h := ContDiffAt.fun_comp (xStar, yStar) hf_at
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := theta0))))
    simpa [hP0] using h
  have hh0 : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar) :=
    fun r ↦ by
      have h := ContDiffAt.fun_comp (xStar, yStar) (hh_at r)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := theta0))))
      simpa [hP0] using h
  have hg0 : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar) :=
    fun s ↦ by
      have h := ContDiffAt.fun_comp (xStar, yStar) (hg_at s)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := theta0))))
      simpa [hP0] using h
  have hH0 : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar := fun j ↦ by
    have h := ContDiffAt.fun_comp xStar (hH_at j)
      (contDiffAt_id.prodMk (contDiffAt_const (c := theta0)))
    simpa [hP0] using h
  have hG0 : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar := fun i ↦ by
    have h := ContDiffAt.fun_comp xStar (hG_at i)
      (contDiffAt_id.prodMk (contDiffAt_const (c := theta0)))
    simpa [hP0] using h
  let wStar : ιG → ℝ := vStar + fun i ↦ P.upperIneq i xStar
  let ξStar : ιg → ℝ := lamStar + fun j ↦ P.lowerIneq j xStar yStar
  let zStar : PD := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
  let β : Finset ιG := Finset.univ.filter fun i : ιG ↦ P.upperIneq i xStar = 0
  let α : Finset ιg := P.lowerActiveFinset xStar yStar
  obtain ⟨-, -, hstrict0, hinv0⟩ :=
    hasStrictFDerivAt_and_isInvertible_kojimaMap_of_hasUpperJUC P hf0 hh0 hg0 hH0 hG0 hjuc
  have hfull0 : P.HasFullKKT xStar uStar vStar yStar μStar lamStar := ⟨hjuc.1, hjuc.2.2.2.1.1⟩
  have hkoj0 : P.kojimaMap zStar = 0 := (kojimaMap_eq_zero_of_hasFullKKT P hfull0).2.2.2.2
  have hw_zStar : (∀ i ∈ β, 0 < wStar i) ∧ (∀ i ∉ β, wStar i < 0) ∧
      (∀ j ∈ α, 0 < ξStar j) ∧ (∀ j ∉ α, ξStar j < 0) := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hi' : i ∈ P.upperActive xStar := P.mem_upperActive_iff.2 (Finset.mem_filter.1 hi).2
      simpa [wStar, P.mem_upperActive_iff.1 hi'] using hjuc.2.2.1 i hi'
    · have hi' : i ∉ P.upperActive xStar := fun h ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, P.mem_upperActive_iff.1 h⟩)
      have hv0' : vStar i = 0 :=
        (mul_eq_zero.1 (hjuc.1.2.2.1 i)).resolve_right (P.mem_upperActive_iff.not.1 hi')
      simpa [wStar, hv0'] using lt_of_le_of_ne (hjuc.1.1.2 i) hi'
    · have hj' : j ∈ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.1 hj
      simpa [ξStar, P.mem_lowerActive_iff.1 hj'] using hjuc.2.2.2.1.2.2.1 j
    · have hj' : j ∉ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.not.1 hj
      have hl0 : lamStar j = 0 :=
        (mul_eq_zero.1 (hjuc.2.2.2.1.1.2.2.1 j)).resolve_right hj'
      simpa [ξStar, hl0] using lt_of_le_of_ne (hjuc.2.2.2.1.1.1.2 j) hj'
  let Fsm : Θ × PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg := fun q ↦
    flipUpperIneq ((Ppert q.1).genEqMap
      ((q.2.1.1, q.2.1.2.1, fun i ↦ if i ∈ β then q.2.1.2.2 i else 0),
       (q.2.2.1, q.2.2.2.1, fun j ↦ if j ∈ α then q.2.2.2.2 j else 0))) +
      ineqPad (-fun i ↦ if i ∈ β then 0 else q.2.1.2.2 i)
        (fun j ↦ if j ∈ α then 0 else q.2.2.2.2 j)
  have hkoj_eq_Fsm : ∀ θ z,
      (∀ i ∈ β, 0 ≤ z.1.2.2 i) → (∀ i ∉ β, z.1.2.2 i ≤ 0) →
      (∀ j ∈ α, 0 ≤ z.2.2.2 j) → (∀ j ∉ α, z.2.2.2 j ≤ 0) →
      (Ppert θ).kojimaMap z = Fsm (θ, z) := fun θ z hw1 hw2 hξ1 hξ2 ↦ by
    have hpw : posPart z.1.2.2 = fun i ↦ if i ∈ β then z.1.2.2 i else 0 := funext fun i ↦ by
      by_cases hi : i ∈ β <;> simp [posPart_apply, hi, hw1, hw2]
    have hnw : negPart z.1.2.2 = fun i ↦ if i ∈ β then 0 else z.1.2.2 i := funext fun i ↦ by
      by_cases hi : i ∈ β <;> simp [negPart_apply, hi, hw1, hw2]
    have hpξ : posPart z.2.2.2 = fun j ↦ if j ∈ α then z.2.2.2 j else 0 := funext fun j ↦ by
      by_cases hj : j ∈ α <;> simp [posPart_apply, hj, hξ1, hξ2]
    have hnξ : negPart z.2.2.2 = fun j ↦ if j ∈ α then 0 else z.2.2.2 j := funext fun j ↦ by
      by_cases hj : j ∈ α <;> simp [negPart_apply, hj, hξ1, hξ2]
    rw [kojimaMap_eq_flipUpperIneq_genEqMap_add, projPos_def, hpw, hnw, hpξ, hnξ]
  have hw_ev_z : ∀ᶠ z : PrimalDual X Y ιH ιG ιh ιg in 𝓝 zStar,
      (∀ i ∈ β, 0 ≤ z.1.2.2 i) ∧ (∀ i ∉ β, z.1.2.2 i ≤ 0) ∧
      (∀ j ∈ α, 0 ≤ z.2.2.2 j) ∧ (∀ j ∉ α, z.2.2.2 j ≤ 0) :=
    (Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ β
      · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst))).continuousAt.tendsto).eventually
            (Ioi_mem_nhds (hw_zStar.1 i hi))).mono fun _ h _ ↦ h.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hi).and
    ((Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ β
      · exact Eventually.of_forall fun _ h ↦ absurd hi h
      · exact ((((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst))).continuousAt.tendsto).eventually
            (Iio_mem_nhds (hw_zStar.2.1 i hi))).mono fun _ h _ ↦ h.le).and
    ((Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
          continuous_snd))).continuousAt.tendsto).eventually
            (Ioi_mem_nhds (hw_zStar.2.2.1 j hj))).mono fun _ h _ ↦ h.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · exact Eventually.of_forall fun _ h ↦ absurd hj h
      · exact ((((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
          continuous_snd))).continuousAt.tendsto).eventually
            (Iio_mem_nhds (hw_zStar.2.2.2 j hj))).mono fun _ h _ ↦ h.le)))
  have hFsm_cd : ContDiffAt ℝ 1 Fsm (theta0, zStar) := by
    let q₀ : Θ × PrimalDual X Y ιH ιG ιh ιg := (theta0, zStar)
    let L_all : (X × Y × Θ) × (ιh → ℝ) × (ιg → ℝ) → ℝ := fun r ↦
      (Ppert r.1.2.2).obj r.1.1 r.1.2.1 +
        (∑ i : ιh, r.2.1 i * (Ppert r.1.2.2).lowerEq i r.1.1 r.1.2.1) -
        (∑ j : ιg, r.2.2 j * (Ppert r.1.2.2).lowerIneq j r.1.1 r.1.2.1)
    let r₀ : (X × Y × Θ) × (ιh → ℝ) × (ιg → ℝ) :=
      ((xStar, yStar, theta0), (μStar, fun j ↦ if j ∈ α then ξStar j else 0))
    have hL_cd : ContDiffAt ℝ 2 L_all r₀ := by
      have hp1 : ContDiff ℝ 2 (fun r : (X × Y × Θ) × (ιh → ℝ) × (ιg → ℝ) ↦ r.1) := by fun_prop
      exact ((hf_at.comp r₀ hp1.contDiffAt).add (ContDiffAt.sum fun i _ ↦
        (by fun_prop : ContDiffAt ℝ 2 (fun r ↦ r.2.1 i) r₀).mul
          ((hh_at i).comp r₀ hp1.contDiffAt))).sub
        (ContDiffAt.sum fun j _ ↦ (by fun_prop : ContDiffAt ℝ 2 (fun r ↦ r.2.2 j) r₀).mul
          ((hg_at j).comp r₀ hp1.contDiffAt))
    have hq_lam : ContDiff ℝ 2 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ fun j : ιg ↦
        if j ∈ α then q.2.2.2.2 j else 0) :=
      contDiff_pi.2 fun j ↦ by
        by_cases hj : j ∈ α
        · simpa only [hj, ↓reduceIte] using
            (by fun_prop : ContDiff ℝ 2 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.2.2.2 j))
        · simpa only [hj, ↓reduceIte] using
            (contDiff_const : ContDiff ℝ 2 (fun _ : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ (0 : ℝ)))
    have hLx_un : ContDiffAt ℝ 2 (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        fun x' : X ↦ (Ppert q.1).lagrangian x' q.2.2.1 q.2.2.2.1
          (fun j ↦ if j ∈ α then q.2.2.2.2 j else 0)) (q₀, xStar) := by
      have hsub : (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ fun x' : X ↦
          (Ppert q.1).lagrangian x' q.2.2.1 q.2.2.2.1
            (fun j ↦ if j ∈ α then q.2.2.2.2 j else 0)) =
          fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦ L_all ((s.2, s.1.2.2.1, s.1.1),
            (s.1.2.2.2.1, fun j ↦ if j ∈ α then s.1.2.2.2.2 j else 0)) := by
        funext ⟨q, x'⟩; simp [L_all, ConstrainedMinimax.lagrangian_apply]
      rw [hsub]
      refine ContDiffAt.fun_comp (q₀, xStar) hL_cd ?_
      exact ((contDiffAt_snd).prodMk ((by fun_prop : ContDiffAt ℝ 2
          (fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦ s.1.2.2.1) (q₀, xStar)).prodMk
          (by fun_prop))).prodMk
        ((by fun_prop : ContDiffAt ℝ 2
          (fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦ s.1.2.2.2.1) (q₀, xStar)).prodMk
          (hq_lam.contDiffAt.comp (q₀, xStar) contDiffAt_fst))
    have hLy_un : ContDiffAt ℝ 2 (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        fun y' : Y ↦ (Ppert q.1).lagrangian q.2.1.1 y' q.2.2.2.1
          (fun j ↦ if j ∈ α then q.2.2.2.2 j else 0)) (q₀, yStar) := by
      have hsub : (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ fun y' : Y ↦
          (Ppert q.1).lagrangian q.2.1.1 y' q.2.2.2.1
            (fun j ↦ if j ∈ α then q.2.2.2.2 j else 0)) =
          fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × Y ↦ L_all ((s.1.2.1.1, s.2, s.1.1),
            (s.1.2.2.2.1, fun j ↦ if j ∈ α then s.1.2.2.2.2 j else 0)) := by
        funext ⟨q, y'⟩; simp [L_all, ConstrainedMinimax.lagrangian_apply]
      rw [hsub]
      refine ContDiffAt.fun_comp (q₀, yStar) hL_cd ?_
      exact (((by fun_prop : ContDiffAt ℝ 2
          (fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × Y ↦ s.1.2.1.1) (q₀, yStar)).prodMk
          (contDiffAt_snd.prodMk (by fun_prop)))).prodMk
        ((by fun_prop : ContDiffAt ℝ 2
          (fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × Y ↦ s.1.2.2.2.1) (q₀, yStar)).prodMk
          (hq_lam.contDiffAt.comp (q₀, yStar) contDiffAt_fst))
    have hqx : ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.1.1) q₀ := by fun_prop
    have hqy : ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.2.1) q₀ := by fun_prop
    have hLx_fd := ContDiffAt.fderiv hLx_un hqx (by norm_num)
    have hLy_fd := ContDiffAt.fderiv hLy_un hqy (by norm_num)
    have hH_fd : ∀ j : ιH, ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        fderiv ℝ ((Ppert q.1).upperEq j) q.2.1.1) q₀ := fun j ↦ by
      have hH_un : ContDiffAt ℝ 2 (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
          fun x' : X ↦ (Ppert q.1).upperEq j x') (q₀, xStar) := by
        have hsub : (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
            fun x' : X ↦ (Ppert q.1).upperEq j x') =
            fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦
              (fun p : X × Θ ↦ (Ppert p.2).upperEq j p.1) (s.2, s.1.1) := rfl
        rw [hsub]
        exact ContDiffAt.fun_comp (q₀, xStar) (hH_at j)
          (by fun_prop : ContDiffAt ℝ 2
            (fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦ (s.2, s.1.1)) (q₀, xStar))
      exact ContDiffAt.fderiv hH_un hqx (by norm_num)
    have hG_fd : ∀ i : ιG, ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        fderiv ℝ ((Ppert q.1).upperIneq i) q.2.1.1) q₀ := fun i ↦ by
      have hG_un : ContDiffAt ℝ 2 (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
          fun x' : X ↦ (Ppert q.1).upperIneq i x') (q₀, xStar) := by
        have hsub : (Function.uncurry fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
            fun x' : X ↦ (Ppert q.1).upperIneq i x') =
            fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦
              (fun p : X × Θ ↦ (Ppert p.2).upperIneq i p.1) (s.2, s.1.1) := rfl
        rw [hsub]
        exact ContDiffAt.fun_comp (q₀, xStar) (hG_at i)
          (by fun_prop : ContDiffAt ℝ 2
            (fun s : (Θ × PrimalDual X Y ιH ιG ιh ιg) × X ↦ (s.2, s.1.1)) (q₀, xStar))
      exact ContDiffAt.fderiv hG_un hqx (by norm_num)
    have hsumH : ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        ∑ j : ιH, q.2.1.2.1 j • fderiv ℝ ((Ppert q.1).upperEq j) q.2.1.1) q₀ :=
      ContDiffAt.sum fun j _ ↦
        (by fun_prop : ContDiffAt ℝ 1
          (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.1.2.1 j) q₀).smul (hH_fd j)
    have hsumG : ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ ∑ i : ιG,
        (if i ∈ β then q.2.1.2.2 i else 0) • fderiv ℝ ((Ppert q.1).upperIneq i) q.2.1.1) q₀ :=
      ContDiffAt.sum fun i _ ↦ by
        by_cases hi : i ∈ β
        · simp only [hi, ↓reduceIte]
          exact (by fun_prop : ContDiffAt ℝ 1
            (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.1.2.2 i) q₀).smul (hG_fd i)
        · simp only [hi, ↓reduceIte, zero_smul]; exact contDiffAt_const
    have hFsm_eq : Fsm = fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        (((InnerProductSpace.toDual ℝ X).symm
            (fderiv ℝ (fun x' ↦ (Ppert q.1).lagrangian x' q.2.2.1 q.2.2.2.1
                (fun j ↦ if j ∈ α then q.2.2.2.2 j else 0)) q.2.1.1 +
              (∑ j : ιH, q.2.1.2.1 j • fderiv ℝ ((Ppert q.1).upperEq j) q.2.1.1) +
              (∑ i : ιG, (if i ∈ β then q.2.1.2.2 i else 0) •
                fderiv ℝ ((Ppert q.1).upperIneq i) q.2.1.1)),
          fun j ↦ (Ppert q.1).upperEq j q.2.1.1,
          fun i ↦ (Ppert q.1).upperIneq i q.2.1.1 - if i ∈ β then 0 else q.2.1.2.2 i),
         ((InnerProductSpace.toDual ℝ Y).symm
            (fderiv ℝ (fun y' ↦ (Ppert q.1).lagrangian q.2.1.1 y' q.2.2.2.1
                (fun j ↦ if j ∈ α then q.2.2.2.2 j else 0)) q.2.2.1),
          fun i ↦ (Ppert q.1).lowerEq i q.2.1.1 q.2.2.1,
          fun j ↦ -(Ppert q.1).lowerIneq j q.2.1.1 q.2.2.1 +
            if j ∈ α then 0 else q.2.2.2.2 j)) := by
      funext q
      dsimp only [Fsm, X, Y]
      rw [ConstrainedMinimax.genEqMap_def, flipUpperIneq_def, ineqPad_def]
      simp only [Prod.mk_add_mk, add_zero, map_add, map_sum, map_smul, sub_eq_add_neg]
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl (Prod.ext rfl ?_))
      · ext i; simp
      · ext j; simp
    rw [hFsm_eq]
    have hxθ : ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ (q.2.1.1, q.1)) q₀ := by
      fun_prop
    have hxyθ : ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        (q.2.1.1, q.2.2.1, q.1)) q₀ := by fun_prop
    have hβ_cd : ∀ i : ιG, ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        if i ∈ β then (0 : ℝ) else q.2.1.2.2 i) q₀ := fun i ↦ by
      by_cases hi : i ∈ β
      · simpa only [hi, ↓reduceIte] using (contDiffAt_const (c := (0 : ℝ)))
      · simpa only [hi, ↓reduceIte] using (by fun_prop : ContDiffAt ℝ 1
          (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.1.2.2 i) q₀)
    have hα_cd : ∀ j : ιg, ContDiffAt ℝ 1 (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦
        if j ∈ α then (0 : ℝ) else q.2.2.2.2 j) q₀ := fun j ↦ by
      by_cases hj : j ∈ α
      · simpa only [hj, ↓reduceIte] using (contDiffAt_const (c := (0 : ℝ)))
      · simpa only [hj, ↓reduceIte] using (by fun_prop : ContDiffAt ℝ 1
          (fun q : Θ × PrimalDual X Y ιH ιG ιh ιg ↦ q.2.2.2.2 j) q₀)
    exact (((((InnerProductSpace.toDual ℝ X).symm.contDiff.contDiffAt.comp q₀
        ((hLx_fd.add hsumH).add hsumG)).prodMk
      ((contDiffAt_pi.2 fun j ↦
          ((hH_at j).of_le one_le_two).comp q₀ hxθ).prodMk
        (contDiffAt_pi.2 fun i ↦
          (((hG_at i).of_le one_le_two).comp q₀ hxθ).sub (hβ_cd i)))).prodMk
      (((InnerProductSpace.toDual ℝ Y).symm.contDiff.contDiffAt.comp q₀ hLy_fd).prodMk
        ((contDiffAt_pi.2 fun i ↦
            ((hh_at i).of_le one_le_two).comp q₀ hxyθ).prodMk
          (contDiffAt_pi.2 fun j ↦
            ((((hg_at j).of_le one_le_two).comp q₀ hxyθ).neg).add (hα_cd j))))))
  have hFsm_z_ev : (fun z ↦ Fsm (theta0, z)) =ᶠ[𝓝 zStar] P.kojimaMap :=
    hw_ev_z.mono fun z hz ↦ (hkoj_eq_Fsm theta0 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).symm.trans
      (by rw [hP0])
  have hFsm_inv :
      (fderiv ℝ Fsm (theta0, zStar) ∘L ContinuousLinearMap.inr ℝ Θ PD).IsInvertible := by
    have h1 : HasFDerivAt (fun z ↦ Fsm (theta0, z))
        (fderiv ℝ Fsm (theta0, zStar) ∘L ContinuousLinearMap.inr ℝ Θ PD) zStar :=
      (hFsm_cd.differentiableAt one_ne_zero).hasFDerivAt.comp zStar
        (hasFDerivAt_prodMk_right theta0 zStar)
    have h2 := hstrict0.hasFDerivAt.congr_of_eventuallyEq hFsm_z_ev
    rw [h1.unique h2]
    exact hinv0
  let Z : Θ → PD := hFsm_cd.implicitFunction one_ne_zero hFsm_inv
  have hZ0 : Z theta0 = zStar := hFsm_cd.implicitFunction_apply_self one_ne_zero hFsm_inv
  have hZ_cd : ContDiffAt ℝ 1 Z theta0 := hFsm_cd.contDiffAt_implicitFunction one_ne_zero hFsm_inv
  have hFsm0 : Fsm (theta0, zStar) = 0 := by
    rw [← hkoj_eq_Fsm theta0 zStar (fun i hi ↦ (hw_zStar.1 i hi).le)
      (fun i hi ↦ (hw_zStar.2.1 i hi).le) (fun j hj ↦ (hw_zStar.2.2.1 j hj).le)
      (fun j hj ↦ (hw_zStar.2.2.2 j hj).le), hP0, hkoj0]
  have hZ_sol : ∀ᶠ θ in 𝓝 theta0, Fsm (θ, Z θ) = 0 := by
    simpa [hFsm0] using hFsm_cd.eventually_apply_implicitFunction one_ne_zero hFsm_inv
  have hZ_uniq : ∀ᶠ q in 𝓝 (theta0, zStar), Fsm q = 0 ↔ Z q.1 = q.2 := by
    simpa [hFsm0] using hFsm_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hFsm_inv
  let x : Θ → X := fun θ ↦ (Z θ).1.1
  let u : Θ → ιH → ℝ := fun θ ↦ (Z θ).1.2.1
  let v : Θ → ιG → ℝ := fun θ i ↦ if i ∈ β then (Z θ).1.2.2 i else 0
  let y : Θ → Y := fun θ ↦ (Z θ).2.1
  let μ : Θ → ιh → ℝ := fun θ ↦ (Z θ).2.2.1
  let lam : Θ → ιg → ℝ := fun θ j ↦ if j ∈ α then (Z θ).2.2.2 j else 0
  have hx0 : x theta0 = xStar := congr_arg (fun z : PD ↦ z.1.1) hZ0
  have hu0 : u theta0 = uStar := congr_arg (fun z : PD ↦ z.1.2.1) hZ0
  have hv0 : v theta0 = vStar := funext fun i ↦ by
    have hwi : (Z theta0).1.2.2 i = wStar i :=
      congr_fun (congr_arg (fun z : PD ↦ z.1.2.2) hZ0) i
    dsimp only [v]; rw [hwi]
    by_cases hi : i ∈ β
    · have hi' : P.upperIneq i xStar = 0 := (Finset.mem_filter.1 hi).2
      simp [hi, wStar, hi']
    · have hi' : i ∉ P.upperActive xStar := fun h ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, P.mem_upperActive_iff.1 h⟩)
      have hv0' : vStar i = 0 := (mul_eq_zero.1 (hjuc.1.2.2.1 i)).resolve_right
        (P.mem_upperActive_iff.not.1 hi')
      simp [hi, hv0']
  have hy0 : y theta0 = yStar := congr_arg (fun z : PD ↦ z.2.1) hZ0
  have hμ0 : μ theta0 = μStar := congr_arg (fun z : PD ↦ z.2.2.1) hZ0
  have hlam0 : lam theta0 = lamStar := funext fun j ↦ by
    have hξj : (Z theta0).2.2.2 j = ξStar j :=
      congr_fun (congr_arg (fun z : PD ↦ z.2.2.2) hZ0) j
    dsimp only [lam]; rw [hξj]
    by_cases hj : j ∈ α
    · have hj' : P.lowerIneq j xStar yStar = 0 :=
        P.mem_lowerActive_iff.1 (P.mem_lowerActiveFinset_iff.1 hj)
      simp [hj, ξStar, hj']
    · have hj' : j ∉ P.lowerActive xStar yStar := P.mem_lowerActiveFinset_iff.not.1 hj
      have hl0 : lamStar j = 0 := (mul_eq_zero.1 (hjuc.2.2.2.1.1.2.2.1 j)).resolve_right hj'
      simp [hj, hl0]
  have hx_cont : ContinuousAt x theta0 := hZ_cd.continuousAt.fst.fst
  have hu_cont : ContinuousAt u theta0 := hZ_cd.continuousAt.fst.snd.fst
  have hv_cont : ContinuousAt v theta0 := continuousAt_pi.2 fun i ↦ by
    by_cases hi : i ∈ β
    · have hci : ContinuousAt (fun θ ↦ (Z θ).1.2.2 i) theta0 :=
        continuousAt_pi.1 hZ_cd.continuousAt.fst.snd.snd i
      simpa [v, hi] using hci
    · simp only [v, hi, ↓reduceIte]; exact continuousAt_const
  have hy_cont : ContinuousAt y theta0 := hZ_cd.continuousAt.snd.fst
  have hμ_cont : ContinuousAt μ theta0 := hZ_cd.continuousAt.snd.snd.fst
  have hlam_cont : ContinuousAt lam theta0 := continuousAt_pi.2 fun j ↦ by
    by_cases hj : j ∈ α
    · have hcj : ContinuousAt (fun θ ↦ (Z θ).2.2.2 j) theta0 :=
        continuousAt_pi.1 hZ_cd.continuousAt.snd.snd.snd j
      simpa [lam, hj] using hcj
    · simp only [lam, hj, ↓reduceIte]; exact continuousAt_const
  have hZ_cd_ev : ∀ᶠ θ in 𝓝 theta0,
      ContDiffAt ℝ 1 x θ ∧ ContDiffAt ℝ 1 u θ ∧ ContDiffAt ℝ 1 v θ ∧
      ContDiffAt ℝ 1 y θ ∧ ContDiffAt ℝ 1 μ θ ∧ ContDiffAt ℝ 1 lam θ :=
    (hZ_cd.eventually (by simp)).mono fun θ hZ ↦
      ⟨contDiffAt_fst.comp θ (contDiffAt_fst.comp θ hZ),
       contDiffAt_fst.comp θ (contDiffAt_snd.comp θ (contDiffAt_fst.comp θ hZ)),
       contDiffAt_pi.2 fun i ↦ by
         by_cases hi : i ∈ β
         · exact (contDiffAt_pi.1 (contDiffAt_snd.comp θ (contDiffAt_snd.comp θ
             (contDiffAt_fst.comp θ hZ))) i).congr_of_eventuallyEq
             (Eventually.of_forall fun θ' ↦ by simp [v, hi])
         · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
             (Eventually.of_forall fun θ' ↦ by simp [v, hi]),
       contDiffAt_fst.comp θ (contDiffAt_snd.comp θ hZ),
       contDiffAt_fst.comp θ (contDiffAt_snd.comp θ (contDiffAt_snd.comp θ hZ)),
       contDiffAt_pi.2 fun j ↦ by
         by_cases hj : j ∈ α
         · exact (contDiffAt_pi.1 (contDiffAt_snd.comp θ (contDiffAt_snd.comp θ
             (contDiffAt_snd.comp θ hZ))) j).congr_of_eventuallyEq
             (Eventually.of_forall fun θ' ↦ by simp [lam, hj])
         · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
             (Eventually.of_forall fun θ' ↦ by simp [lam, hj])⟩
  have hw_signs : ∀ᶠ θ in 𝓝 theta0,
      (∀ i ∈ β, 0 < (Z θ).1.2.2 i) ∧ (∀ i ∉ β, (Z θ).1.2.2 i < 0) :=
    (Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ β
      · have hw_c : ContinuousAt (fun θ ↦ (Z θ).1.2.2 i) theta0 :=
          continuousAt_pi.1 hZ_cd.continuousAt.fst.snd.snd i
        exact (hw_c.tendsto.eventually (Ioi_mem_nhds
          (by simpa [hZ0] using hw_zStar.1 i hi))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hi).and
    (Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ β
      · exact Eventually.of_forall fun _ h ↦ absurd hi h
      · have hw_c : ContinuousAt (fun θ ↦ (Z θ).1.2.2 i) theta0 :=
          continuousAt_pi.1 hZ_cd.continuousAt.fst.snd.snd i
        exact (hw_c.tendsto.eventually (Iio_mem_nhds
          (by simpa [hZ0] using hw_zStar.2.1 i hi))).mono fun _ h _ ↦ h)
  have hξ_signs : ∀ᶠ θ in 𝓝 theta0,
      (∀ j ∈ α, 0 < (Z θ).2.2.2 j) ∧ (∀ j ∉ α, (Z θ).2.2.2 j < 0) :=
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · have hξ_c : ContinuousAt (fun θ ↦ (Z θ).2.2.2 j) theta0 :=
          continuousAt_pi.1 hZ_cd.continuousAt.snd.snd.snd j
        exact (hξ_c.tendsto.eventually (Ioi_mem_nhds
          (by simpa [hZ0] using hw_zStar.2.2.1 j hj))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hj).and
    (Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ α
      · exact Eventually.of_forall fun _ h ↦ absurd hj h
      · have hξ_c : ContinuousAt (fun θ ↦ (Z θ).2.2.2 j) theta0 :=
          continuousAt_pi.1 hZ_cd.continuousAt.snd.snd.snd j
        exact (hξ_c.tendsto.eventually (Iio_mem_nhds
          (by simpa [hZ0] using hw_zStar.2.2.2 j hj))).mono fun _ h _ ↦ h)
  have hact_kkt : ∀ᶠ θ in 𝓝 theta0,
      (Ppert θ).HasFullKKT (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
      (Ppert θ).HasUpperStrictCompl (x θ) (v θ) ∧
      (Ppert θ).HasLowerStrictCompl (x θ) (y θ) (lam θ) ∧
      (Ppert θ).upperActive (x θ) = P.upperActive xStar ∧
      (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar := by
    filter_upwards [hZ_sol, hw_signs, hξ_signs] with θ hsol hws hξs
    have hpw : posPart (Z θ).1.2.2 = v θ := funext fun i ↦ by
      by_cases hi : i ∈ β
      · simp [posPart_apply, v, hi, (hws.1 i hi).le]
      · simp [posPart_apply, v, hi, (hws.2 i hi).le]
    have hnw : negPart (Z θ).1.2.2 = fun i ↦ if i ∈ β then 0 else (Z θ).1.2.2 i :=
      funext fun i ↦ by
        by_cases hi : i ∈ β
        · simp [negPart_apply, hi, (hws.1 i hi).le]
        · simp [negPart_apply, hi, (hws.2 i hi).le]
    have hpξ : posPart (Z θ).2.2.2 = lam θ := funext fun j ↦ by
      by_cases hj : j ∈ α
      · simp [posPart_apply, lam, hj, (hξs.1 j hj).le]
      · simp [posPart_apply, lam, hj, (hξs.2 j hj).le]
    have hnξ : negPart (Z θ).2.2.2 = fun j ↦ if j ∈ α then 0 else (Z θ).2.2.2 j :=
      funext fun j ↦ by
        by_cases hj : j ∈ α
        · simp [negPart_apply, hj, (hξs.1 j hj).le]
        · simp [negPart_apply, hj, (hξs.2 j hj).le]
    have hkoj_sm : (Ppert θ).kojimaMap (Z θ) = 0 :=
      (hkoj_eq_Fsm θ (Z θ) (fun i hi ↦ (hws.1 i hi).le) (fun i hi ↦ (hws.2 i hi).le)
        (fun j hj ↦ (hξs.1 j hj).le) (fun j hj ↦ (hξs.2 j hj).le)).trans hsol
    have hkoj_sm' : (Ppert θ).kojimaMap ((x θ, u θ, (Z θ).1.2.2), (y θ, μ θ, (Z θ).2.2.2)) =
        flipUpperIneq 0 := by
      dsimp only [x, u, y, μ]; rw [hkoj_sm, map_zero]
    have hge_mem := mem_genEq_add_kktNormalCone_of_kojimaMap_eq (Ppert θ) hkoj_sm'
    rw [mem_vadd_set_iff_sub_mem, zero_sub, mem_kktNormalCone_iff, mem_kktCone_iff,
      (Ppert θ).genEqMap_def, hpw, hpξ] at hge_mem
    rcases hge_mem with ⟨⟨hv_nn, hlam_nn⟩, h11, h121, h122, h21, h221, h222⟩
    have hHeq : ∀ j : ιH, (Ppert θ).upperEq j (x θ) = 0 := fun j ↦
      neg_eq_zero.1 (congr_fun h121 j)
    have hGineq : ∀ i : ιG, (Ppert θ).upperIneq i (x θ) ≤ 0 ∧
        v θ i * (Ppert θ).upperIneq i (x θ) = 0 := fun i ↦ by
      have hi := h122 i
      change -(-(Ppert θ).upperIneq i (x θ)) ≤ 0 ∧
        (-(-(Ppert θ).upperIneq i (x θ))) * v θ i = 0 at hi
      rw [neg_neg, mul_comm] at hi; exact hi
    have hheq : ∀ i : ιh, (Ppert θ).lowerEq i (x θ) (y θ) = 0 := fun i ↦
      neg_eq_zero.1 (congr_fun h221 i)
    have hgineq : ∀ j : ιg, (Ppert θ).lowerIneq j (x θ) (y θ) ≤ 0 ∧
        lam θ j * (Ppert θ).lowerIneq j (x θ) (y θ) = 0 := fun j ↦ by
      have hj := h222 j
      change -(-(Ppert θ).lowerIneq j (x θ) (y θ)) ≤ 0 ∧
        (-(-(Ppert θ).lowerIneq j (x θ) (y θ))) * lam θ j = 0 at hj
      rw [neg_neg, mul_comm] at hj; exact hj
    have hXstat : fderiv ℝ (fun x' ↦ (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) (x θ) +
        (∑ j : ιH, u θ j • fderiv ℝ ((Ppert θ).upperEq j) (x θ)) +
        (∑ i : ιG, v θ i • fderiv ℝ ((Ppert θ).upperIneq i) (x θ)) = 0 := by
      simp only [Prod.fst_neg, neg_eq_zero] at h11
      exact (InnerProductSpace.toDual ℝ X).symm.injective (by simpa only [map_zero] using h11)
    have hYstat : fderiv ℝ (fun y' ↦ (Ppert θ).lagrangian (x θ) y' (μ θ) (lam θ)) (y θ) = 0 := by
      simp only [Prod.snd_neg, Prod.fst_neg, neg_eq_zero] at h21
      exact (InnerProductSpace.toDual ℝ Y).symm.injective (by simpa only [map_zero] using h21)
    have hsm3 : ∀ i : ιG, (Ppert θ).upperIneq i (x θ) - (if i ∈ β then 0 else (Z θ).1.2.2 i) =
        0 := fun i ↦ by
      have hi := congr_fun (congr_arg (fun z : PD ↦ z.1.2.2) hkoj_sm) i
      dsimp only [x]
      rw [(Ppert θ).kojimaMap_def, hnw] at hi
      exact hi
    have hsm6 : ∀ j : ιg, -(Ppert θ).lowerIneq j (x θ) (y θ) +
        (if j ∈ α then 0 else (Z θ).2.2.2 j) = 0 := fun j ↦ by
      have hj := congr_fun (congr_arg (fun z : PD ↦ z.2.2.2) hkoj_sm) j
      dsimp only [x, y]
      rw [(Ppert θ).kojimaMap_def, hnξ] at hj
      exact hj
    have hup_act : (Ppert θ).upperActive (x θ) = P.upperActive xStar := by
      ext i; rw [(Ppert θ).mem_upperActive_iff, P.mem_upperActive_iff]
      constructor
      · intro h0
        by_contra hi
        have hib : i ∉ β := fun h ↦ hi (Finset.mem_filter.1 h).2
        have hs := hsm3 i; simp only [hib, ↓reduceIte, h0, zero_sub, neg_eq_zero] at hs
        linarith [hws.2 i hib]
      · intro h0
        have hi : i ∈ β := Finset.mem_filter.2 ⟨Finset.mem_univ i, h0⟩
        have hs := hsm3 i; simpa [hi] using hs
    have hlow_act : (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar := by
      ext j; rw [(Ppert θ).mem_lowerActive_iff, P.mem_lowerActive_iff]
      constructor
      · intro h0
        by_contra hj
        have hj' : j ∉ α := fun h ↦ hj (P.mem_lowerActive_iff.1 (P.mem_lowerActiveFinset_iff.1 h))
        have hs := hsm6 j; simp only [hj', ↓reduceIte, h0, neg_zero, zero_add] at hs
        linarith [hξs.2 j hj']
      · intro h0
        have hj : j ∈ α := P.mem_lowerActiveFinset_iff.2 (P.mem_lowerActive_iff.2 h0)
        have hs := hsm6 j; simpa [hj] using hs
    have hsc_up : (Ppert θ).HasUpperStrictCompl (x θ) (v θ) := fun i hi ↦ by
      rw [hup_act, P.mem_upperActive_iff] at hi
      have hib : i ∈ β := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      have hG0' : (Ppert θ).upperIneq i (x θ) = 0 := by simpa [hib] using hsm3 i
      simpa [v, hib, hG0'] using hws.1 i hib
    have hsc_low : (Ppert θ).HasLowerStrictCompl (x θ) (y θ) (lam θ) := fun j ↦ by
      by_cases hj : j ∈ α
      · have hg0' : (Ppert θ).lowerIneq j (x θ) (y θ) = 0 := by simpa [hj] using hsm6 j
        simpa [lam, hj, hg0'] using hξs.1 j hj
      · have hg_eq : (Ppert θ).lowerIneq j (x θ) (y θ) = (Z θ).2.2.2 j := by
          have hs := hsm6 j; simp only [hj, ↓reduceIte] at hs; linarith
        simpa [lam, hj, hg_eq] using hξs.2 j hj
    exact ⟨⟨⟨⟨hHeq, fun i ↦ (hGineq i).1⟩, hv_nn, fun i ↦ (hGineq i).2, hXstat⟩,
        ⟨⟨hheq, fun j ↦ (hgineq j).1⟩, hlam_nn, fun j ↦ (hgineq j).2, hYstat⟩⟩,
      hsc_up, hsc_low, hup_act, hlow_act⟩
  let zPert : Θ → PD → PD := fun θ p ↦
    ((p.1.1, p.1.2.1, p.1.2.2 + fun i ↦ (Ppert θ).upperIneq i p.1.1),
     (p.2.1, p.2.2.1, p.2.2.2 + fun j ↦ (Ppert θ).lowerIneq j p.1.1 p.2.1))
  let z'_Star : PD := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
  have hzPert_cont : ContinuousAt (fun q : Θ × PD ↦ (q.1, zPert q.1 q.2)) (theta0, z'_Star) := by
    have hqx_c : ContinuousAt (fun q : Θ × PD ↦ q.2.1.1) (theta0, z'_Star) :=
      continuousAt_snd.fst.fst
    have hqu_c : ContinuousAt (fun q : Θ × PD ↦ q.2.1.2.1) (theta0, z'_Star) :=
      continuousAt_snd.fst.snd.fst
    have hqw_c : ContinuousAt (fun q : Θ × PD ↦ q.2.1.2.2) (theta0, z'_Star) :=
      continuousAt_snd.fst.snd.snd
    have hqy_c : ContinuousAt (fun q : Θ × PD ↦ q.2.2.1) (theta0, z'_Star) :=
      continuousAt_snd.snd.fst
    have hqμ_c : ContinuousAt (fun q : Θ × PD ↦ q.2.2.2.1) (theta0, z'_Star) :=
      continuousAt_snd.snd.snd.fst
    have hqξ_c : ContinuousAt (fun q : Θ × PD ↦ q.2.2.2.2) (theta0, z'_Star) :=
      continuousAt_snd.snd.snd.snd
    have hG_c : ContinuousAt (fun q : Θ × PD ↦ fun i ↦ (Ppert q.1).upperIneq i q.2.1.1)
        (theta0, z'_Star) :=
      continuousAt_pi.2 fun i ↦ (hG_at i).continuousAt.comp_of_eq (hqx_c.prodMk continuousAt_fst)
        rfl
    have hg_c : ContinuousAt (fun q : Θ × PD ↦ fun j ↦ (Ppert q.1).lowerIneq j q.2.1.1 q.2.2.1)
        (theta0, z'_Star) :=
      continuousAt_pi.2 fun j ↦ (hg_at j).continuousAt.comp_of_eq
        (hqx_c.prodMk (hqy_c.prodMk continuousAt_fst)) rfl
    exact continuousAt_fst.prodMk
      ((hqx_c.prodMk (hqu_c.prodMk (hqw_c.fun_add hG_c))).prodMk
       (hqy_c.prodMk (hqμ_c.prodMk (hqξ_c.fun_add hg_c))))
  have hzPert_eq : (theta0, zPert theta0 z'_Star) = (theta0, zStar) := by
    simp [zPert, z'_Star, zStar, wStar, ξStar, hP0]
  have huniq_ev := (hzPert_eq ▸ hzPert_cont.tendsto).eventually
    (hZ_uniq.and (continuousAt_snd.eventually hw_ev_z))
  obtain ⟨rU, hrU, hballU⟩ := Metric.eventually_nhds_iff.1 huniq_ev
  refine ⟨rU, hrU, x, u, v, y, μ, lam, hx0, hu0, hv0, hy0, hμ0, hlam0,
    hx_cont, hu_cont, hv_cont, hy_cont, hμ_cont, hlam_cont, hZ_cd_ev, hact_kkt, ?_⟩
  intro θ hθ x' u' v' y' μ' lam' hp' hkkt'
  have hq' : dist (θ, ((x', u', v'), (y', μ', lam'))) (theta0, z'_Star) < rU := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.1 hθ, Metric.mem_ball.1 hp'⟩
  have hpair := hballU hq'
  have hkoj' := kojimaMap_eq_zero_of_hasFullKKT (Ppert θ) hkkt'
  have hZ_eq' : Z θ = zPert θ ((x', u', v'), (y', μ', lam')) := by
    rw [← hpair.1]
    rw [← hkoj_eq_Fsm θ _ hpair.2.1 hpair.2.2.1 hpair.2.2.2.1 hpair.2.2.2.2]
    exact hkoj'.2.2.2.2
  have hpw_eq : posPart (Z θ).1.2.2 = v θ := by
    ext i
    have hsm := congr_arg (fun z : PD ↦ z.1.2.2) hZ_eq'
    have h1 := congr_fun hsm i
    by_cases hi : i ∈ β
    · have hi0 : 0 ≤ (zPert θ ((x', u', v'), (y', μ', lam'))).1.2.2 i := hpair.2.1 i hi
      simp [posPart_apply, v, hi, h1, hi0]
    · have hi0 : (zPert θ ((x', u', v'), (y', μ', lam'))).1.2.2 i ≤ 0 := hpair.2.2.1 i hi
      simp [posPart_apply, v, hi, h1, hi0]
  have hpξ_eq : posPart (Z θ).2.2.2 = lam θ := by
    ext j
    have hsm := congr_arg (fun z : PD ↦ z.2.2.2) hZ_eq'
    have h1 := congr_fun hsm j
    by_cases hj : j ∈ α
    · have hj0 : 0 ≤ (zPert θ ((x', u', v'), (y', μ', lam'))).2.2.2 j := hpair.2.2.2.1 j hj
      simp [posPart_apply, lam, hj, h1, hj0]
    · have hj0 : (zPert θ ((x', u', v'), (y', μ', lam'))).2.2.2 j ≤ 0 := hpair.2.2.2.2 j hj
      simp [posPart_apply, lam, hj, h1, hj0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congr_arg (fun z : PD ↦ z.1.1) hZ_eq').symm
  · exact (congr_arg (fun z : PD ↦ z.1.2.1) hZ_eq').symm
  · have hpos := hkoj'.1
    have hw' : (Z θ).1.2.2 = v' + fun i ↦ (Ppert θ).upperIneq i x' := hZ_eq' ▸ rfl
    rw [← hw'] at hpos
    exact hpos.symm.trans hpw_eq
  · exact (congr_arg (fun z : PD ↦ z.2.1) hZ_eq').symm
  · exact (congr_arg (fun z : PD ↦ z.2.2.1) hZ_eq').symm
  · have hpos := hkoj'.2.2.1
    have hξ' : (Z θ).2.2.2 = lam' + fun j ↦ (Ppert θ).lowerIneq j x' y' := hZ_eq' ▸ rfl
    rw [← hξ'] at hpos
    exact hpos.symm.trans hpξ_eq

end KojimaBranch

end Papers.arxiv_2111_05680
