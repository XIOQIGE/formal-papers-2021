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

public import Papers.arxiv_2111_05680.KojimaBranch
public import Papers.arxiv_2111_05680.PerturbationDerivs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# `$C^1$` Stability and Persistence of Upper JUC (`th1`)

Formalizes Theorem `\label{th1}` from Section 3 of Dai and Zhang (2021, `arXiv:2111.05680v1`): under
upper-level JUC at `(x*, y*)` for `P` and a local `$C^2$` perturbation `Ppert` around `\theta_0`,
there exists a locally unique `$C^1$` primal-dual trajectory `(x(\theta), u(\theta), v(\theta),
y(\theta), \mu(\theta), \lambda(\theta))` satisfying full KKT conditions, upper-level JUC, local
minimax optimality, and exact active-set invariance for `\theta` near `\theta_0`.

## Main declarations

- `exists_c1_stability_of_hasUpperJUC`: `$C^1$` stability, local uniqueness, active-set
  invariance, `HasUpperJUC`, and `IsLocalMinimax` persistence.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

section StabilityTheorem

/-- **`$C^1$` stability under upper-level JUC**: if `(xStar, yStar)` satisfies
`HasUpperJUC` with multipliers `(uStar, vStar, μStar, lamStar)` for `P`, and `Ppert` is a local
`$C^2$` perturbation around `theta0`, then there exists a locally unique `$C^1$`
KKT branch `(x, u, v, y, μ, lam)` on a ball around `theta0` such that `(Ppert θ).HasUpperJUC`,
`(Ppert θ).IsLocalMinimax`, and exact active-set invariance persist for all `θ` near `theta0`. -/
theorem exists_c1_stability_of_hasUpperJUC {n m : ℕ} {ιH ιG ιh ιg : Type*} {Θ : Type*}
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
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
      Metric.ball theta0 δ ⊆ T ∧ Metric.ball xStar ε ⊆ O1 ∧ Metric.ball yStar ε ⊆ O2 ∧
      ∃ x : Θ → EuclideanSpace ℝ (Fin n), ∃ u : Θ → ιH → ℝ, ∃ v : Θ → ιG → ℝ,
      ∃ y : Θ → EuclideanSpace ℝ (Fin m), ∃ μ : Θ → ιh → ℝ, ∃ lam : Θ → ιg → ℝ,
        x theta0 = xStar ∧ u theta0 = uStar ∧ v theta0 = vStar ∧
        y theta0 = yStar ∧ μ theta0 = μStar ∧ lam theta0 = lamStar ∧
        (∀ θ ∈ Metric.ball theta0 δ,
          ((x θ, u θ, v θ), (y θ, μ θ, lam θ)) ∈
            Metric.ball ((xStar, uStar, vStar), (yStar, μStar, lamStar)) ε ∧
          ContDiffAt ℝ 1 x θ ∧ ContDiffAt ℝ 1 u θ ∧ ContDiffAt ℝ 1 v θ ∧
          ContDiffAt ℝ 1 y θ ∧ ContDiffAt ℝ 1 μ θ ∧ ContDiffAt ℝ 1 lam θ ∧
          (Ppert θ).HasFullKKT (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
          (Ppert θ).HasUpperJUC (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
          (Ppert θ).IsLocalMinimax (x θ) (y θ) ∧
          (Ppert θ).upperActive (x θ) = P.upperActive xStar ∧
          (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar ∧
          ∀ x' u' v' y' μ' lam',
            ((x', u', v'), (y', μ', lam')) ∈
              Metric.ball ((xStar, uStar, vStar), (yStar, μStar, lamStar)) ε →
            (Ppert θ).HasFullKKT x' u' v' y' μ' lam' →
            x' = x θ ∧ u' = u θ ∧ v' = v θ ∧ y' = y θ ∧ μ' = μ θ ∧ lam' = lam θ) := by
  classical
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  obtain ⟨rU, hrU, x, u, v, y, μ, lam, hx0, hu0, hv0, hy0, hμ0, hlam0,
      hx_cont, hu_cont, hv_cont, hy_cont, hμ_cont, hlam_cont, hZ_cd_ev, hact_kkt, huniq⟩ :=
    exists_c1_kkt_branch P Ppert hpert hjuc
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
  let β : Finset ιG := Finset.univ.filter fun i : ιG ↦ P.upperIneq i xStar = 0
  let α : Finset ιg := P.lowerActiveFinset xStar yStar
  have hmem_O : ∀ᶠ θ in 𝓝 theta0, (x θ, y θ, θ) ∈ O1 ×ˢ O2 ×ˢ T :=
    (hx_cont.prodMk (hy_cont.prodMk continuousAt_id)).tendsto.eventually
      (hO12T.mem_nhds (by simp [hx0, hy0, hxO1, hyO2, hthetaT]))
  have hobj_d := contAt_pert_lower_derivs (fun x' y' θ ↦ (Ppert θ).obj x' y') hf_at hx0 hy0
    hx_cont hy_cont
  have hlowEq_d := fun i ↦ contAt_pert_lower_derivs
    (fun x' y' θ ↦ (Ppert θ).lowerEq i x' y') (hh_at i) hx0 hy0 hx_cont hy_cont
  have hlowIneq_d := fun j ↦ contAt_pert_lower_derivs
    (fun x' y' θ ↦ (Ppert θ).lowerIneq j x' y') (hg_at j) hx0 hy0 hx_cont hy_cont
  have hupEq_d := fun j ↦ contAt_pert_upper_derivs
    (fun x' θ ↦ (Ppert θ).upperEq j x') (hH_at j) hx0 hx_cont
  have hupIneq_d := fun i ↦ contAt_pert_upper_derivs
    (fun x' θ ↦ (Ppert θ).upperIneq i x') (hG_at i) hx0 hx_cont
  have hlow_licq : ∀ᶠ θ in 𝓝 theta0, (Ppert θ).HasLowerLICQ (x θ) (y θ) := by
    let Φ : Θ → (ιh ⊕ α) → StrongDual ℝ Y := fun θ ↦ Sum.elim
      (fun i ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerEq i (x θ) y') (y θ))
      (fun j ↦ fderiv ℝ (fun y' ↦ (Ppert θ).lowerIneq j.1 (x θ) y') (y θ))
    have hΦ_c : ContinuousAt Φ theta0 := continuousAt_pi.2 fun p ↦ match p with
      | .inl i => (hlowEq_d i).2.1
      | .inr j => (hlowIneq_d j.1).2.1
    have hΦ_0 : LinearIndependent ℝ (Φ theta0) := by
      let e : (ιh ⊕ {j : ιg // j ∈ P.lowerActive xStar yStar}) ≃ (ιh ⊕ α) :=
        Equiv.sumCongr (Equiv.refl ιh)
          (Equiv.subtypeEquiv (Equiv.refl ιg) fun _ ↦ P.mem_lowerActiveFinset_iff.symm)
      have heq : Sum.elim (fun i : ιh ↦ fderiv ℝ (P.lowerEq i xStar) yStar)
          (fun j : {j : ιg // j ∈ P.lowerActive xStar yStar} ↦
            fderiv ℝ (P.lowerIneq j.1 xStar) yStar) = Φ theta0 ∘ e :=
        funext fun p ↦ match p with
          | .inl i => by
              change fderiv ℝ (fun y' ↦ P.lowerEq i xStar y') yStar =
                fderiv ℝ (fun y' ↦ (Ppert theta0).lowerEq i (x theta0) y') (y theta0)
              rw [hP0, hx0, hy0]
          | .inr j => by
              change fderiv ℝ (fun y' ↦ P.lowerIneq j.1 xStar y') yStar =
                fderiv ℝ (fun y' ↦ (Ppert theta0).lowerIneq j.1 (x theta0) y') (y theta0)
              rw [hP0, hx0, hy0]
      have hlicq0 := P.hasLowerLICQ_iff.1 hjuc.2.2.2.1.2.1
      rw [heq] at hlicq0
      exact (linearIndependent_equiv' e rfl).1 hlicq0
    filter_upwards [hact_kkt, hΦ_c.eventually hΦ_0.eventually] with θ ⟨_, _, _, _, hact⟩ hl
    let e : (ιh ⊕ {j : ιg // j ∈ (Ppert θ).lowerActive (x θ) (y θ)}) ≃ (ιh ⊕ α) :=
      Equiv.sumCongr (Equiv.refl ιh) (Equiv.subtypeEquiv (Equiv.refl ιg) fun j ↦ by
        rw [hact]; exact P.mem_lowerActiveFinset_iff.symm)
    have heq : Sum.elim (fun i : ιh ↦ fderiv ℝ ((Ppert θ).lowerEq i (x θ)) (y θ))
        (fun j : {j : ιg // j ∈ (Ppert θ).lowerActive (x θ) (y θ)} ↦
          fderiv ℝ ((Ppert θ).lowerIneq j.1 (x θ)) (y θ)) = Φ θ ∘ e :=
      funext fun p ↦ match p with | .inl _ => rfl | .inr _ => rfl
    rw [(Ppert θ).hasLowerLICQ_iff, heq]; exact hl.comp e e.injective
  have hup_licq : ∀ᶠ θ in 𝓝 theta0, (Ppert θ).HasUpperLICQ (x θ) := by
    let Φ : Θ → (ιH ⊕ β) → StrongDual ℝ X := fun θ ↦ Sum.elim
      (fun j ↦ fderiv ℝ (fun x' ↦ (Ppert θ).upperEq j x') (x θ))
      (fun i ↦ fderiv ℝ (fun x' ↦ (Ppert θ).upperIneq i.1 x') (x θ))
    have hΦ_c : ContinuousAt Φ theta0 := continuousAt_pi.2 fun p ↦ match p with
      | .inl j => (hupEq_d j).1
      | .inr i => (hupIneq_d i.1).1
    have hΦ_0 : LinearIndependent ℝ (Φ theta0) := by
      let e : (ιH ⊕ {i : ιG // i ∈ P.upperActive xStar}) ≃ (ιH ⊕ β) :=
        Equiv.sumCongr (Equiv.refl ιH) (Equiv.subtypeEquiv (Equiv.refl ιG) fun i ↦ by
          simp [β, P.mem_upperActive_iff])
      have heq : Sum.elim (fun j : ιH ↦ fderiv ℝ (P.upperEq j) xStar)
          (fun i : {i : ιG // i ∈ P.upperActive xStar} ↦
            fderiv ℝ (P.upperIneq i.1) xStar) = Φ theta0 ∘ e :=
        funext fun p ↦ match p with
          | .inl j => by
              change fderiv ℝ (P.upperEq j) xStar =
                fderiv ℝ (fun x' ↦ (Ppert theta0).upperEq j x') (x theta0)
              rw [hP0, hx0]
          | .inr i => by
              change fderiv ℝ (P.upperIneq i.1) xStar =
                fderiv ℝ (fun x' ↦ (Ppert theta0).upperIneq i.1 x') (x theta0)
              rw [hP0, hx0]
      have hlicq0 := P.hasUpperLICQ_iff.1 hjuc.2.1
      rw [heq] at hlicq0
      exact (linearIndependent_equiv' e rfl).1 hlicq0
    filter_upwards [hact_kkt, hΦ_c.eventually hΦ_0.eventually] with θ ⟨_, _, _, hact, _⟩ hl
    let e : (ιH ⊕ {i : ιG // i ∈ (Ppert θ).upperActive (x θ)}) ≃ (ιH ⊕ β) :=
      Equiv.sumCongr (Equiv.refl ιH) (Equiv.subtypeEquiv (Equiv.refl ιG) fun i ↦ by
        rw [hact, P.mem_upperActive_iff]; simp [β])
    have heq : Sum.elim (fun j : ιH ↦ fderiv ℝ ((Ppert θ).upperEq j) (x θ))
        (fun i : {i : ιG // i ∈ (Ppert θ).upperActive (x θ)} ↦
          fderiv ℝ ((Ppert θ).upperIneq i.1) (x θ)) = Φ θ ∘ e :=
      funext fun p ↦ match p with | .inl _ => rfl | .inr _ => rfl
    rw [(Ppert θ).hasUpperLICQ_iff, heq]; exact hl.comp e e.injective
  have hcd_pert : ∀ᶠ θ in 𝓝 theta0,
      ContDiffAt ℝ 2 (fun p : X × Y ↦ (Ppert θ).obj p.1 p.2) (x θ, y θ) ∧
      (∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ (Ppert θ).lowerEq i p.1 p.2) (x θ, y θ)) ∧
      (∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ (Ppert θ).lowerIneq j p.1 p.2) (x θ, y θ)) ∧
      (∀ j : ιH, ContDiffAt ℝ 2 ((Ppert θ).upperEq j) (x θ)) ∧
      (∀ i : ιG, ContDiffAt ℝ 2 ((Ppert θ).upperIneq i) (x θ)) := by
    filter_upwards [hmem_O] with θ hmem
    have hxy := hO12T.mem_nhds
      (show (x θ, y θ, θ) ∈ O1 ×ˢ O2 ×ˢ T from ⟨hmem.1, hmem.2.1, hmem.2.2⟩)
    have hx' := hO1T.mem_nhds (show (x θ, θ) ∈ O1 ×ˢ T from ⟨hmem.1, hmem.2.2⟩)
    exact ⟨ContDiffAt.fun_comp (x θ, y θ) (hf_on.contDiffAt hxy)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := θ)))),
      fun i ↦ ContDiffAt.fun_comp (x θ, y θ) ((hh_on i).contDiffAt hxy)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := θ)))),
      fun j ↦ ContDiffAt.fun_comp (x θ, y θ) ((hg_on j).contDiffAt hxy)
        (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := θ)))),
      fun j ↦ by
        have h := ContDiffAt.fun_comp (x θ) ((hH_on j).contDiffAt hx')
          (contDiffAt_id.prodMk (contDiffAt_const (c := θ)))
        exact h,
      fun i ↦ by
        have h := ContDiffAt.fun_comp (x θ) ((hG_on i).contDiffAt hx')
          (contDiffAt_id.prodMk (contDiffAt_const (c := θ)))
        exact h⟩
  have hlow_juc : ∀ᶠ θ in 𝓝 theta0, (Ppert θ).HasLowerJUC (x θ) (y θ) (μ θ) (lam θ) :=
    pert_eventually_hasLowerJUC P Ppert hP0 hx0 hy0 hμ0 hlam0 hμ_cont hlam_cont hjuc.2.2.2.1
      (hact_kkt.and hlow_licq |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.1.2, h2, h1.2.2.1, h1.2.2.2.2⟩)
      (hcd_pert.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
      hobj_d.2.1 (fun i ↦ (hlowEq_d i).2.1) (fun j ↦ (hlowIneq_d j).2.1)
      hobj_d.2.2.2.1 (fun r ↦ (hlowEq_d r).2.2.2.1) (fun s ↦ (hlowIneq_d s).2.2.2.1)
  have hschur_cont : ∀ i k : Fin n, ContinuousAt (fun θ ↦ (Ppert θ).schurReducedHessian α
      (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) i k) theta0 :=
    pert_schurReducedHessian_continuousAt P Ppert hP0 hx0 hy0 hμ0 hlam0
      hu_cont hv_cont hμ_cont hlam_cont hf0 hh0 hg0 hjuc.2.2.2.1
      (hcd_pert.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
      hobj_d hlowEq_d hlowIneq_d (fun j ↦ (hupEq_d j).2) (fun r ↦ (hupIneq_d r).2)
  have hup_ssosc : ∀ᶠ θ in 𝓝 theta0, ∀ d ∈ (Ppert θ).upperCriticalCone (x θ) (y θ) (μ θ) (lam θ),
      d ≠ 0 → 0 < d.ofLp ⬝ᵥ ((Ppert θ).schurReducedHessian ((Ppert θ).lowerActiveFinset (x θ)
        (y θ)) (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) *ᵥ d.ofLp) := by
    by_contra hnot
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.1 (hact_kkt.and hcd_pert)
    have hseq : ∀ k : ℕ, ∃ θ ∈ Metric.ball theta0 (min r₀ (1 / (k + 1 : ℝ))),
        ∃ d ∈ (Ppert θ).upperCriticalCone (x θ) (y θ) (μ θ) (lam θ), d ≠ 0 ∧
          d.ofLp ⬝ᵥ ((Ppert θ).schurReducedHessian ((Ppert θ).lowerActiveFinset (x θ) (y θ))
            (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) *ᵥ d.ofLp) ≤ 0 := fun k ↦ by
      by_contra hall; push Not at hall
      exact hnot (Metric.eventually_nhds_iff.2 ⟨min r₀ (1 / (k + 1 : ℝ)),
        lt_min hr₀ (one_div_pos.2 (Nat.cast_add_one_pos k)), hall⟩)
    choose θs hθ_mem d hd_cone hd_ne hd_le using hseq
    have hθ_tend : Tendsto θs atTop (𝓝 theta0) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
      (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.1 (hθ_mem k)).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
    let w : ℕ → X := fun k ↦ ‖d k‖⁻¹ • d k
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hw_tend⟩ := (isCompact_sphere (0 : X) 1).tendsto_subseq
      (x := w) fun k ↦ by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hd_ne k))]
    have hwStar_ne : wStar ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hwStar_mem; norm_num at hwStar_mem
    have hθφ := hθ_tend.comp hφ_mono.tendsto_atTop
    have hLx_cont : ContinuousAt (fun θ ↦ fderiv ℝ (fun x' ↦
        (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) (x θ)) theta0 := by
      have hev : ∀ᶠ θ in 𝓝 theta0, fderiv ℝ (fun x' ↦
          (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) (x θ) =
          fderiv ℝ (fun x' ↦ (Ppert θ).obj x' (y θ)) (x θ) +
          (∑ i : ιh, μ θ i • fderiv ℝ (fun x' ↦ (Ppert θ).lowerEq i x' (y θ)) (x θ)) -
          (∑ j : ιg, lam θ j • fderiv ℝ (fun x' ↦ (Ppert θ).lowerIneq j x' (y θ)) (x θ)) :=
        hcd_pert.mono fun θ hcd ↦ by
          have hfd := (hcd.1.comp (x θ)
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
          have hhd := fun i ↦ ((hcd.2.1 i).comp (x θ)
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
          have hgd := fun j ↦ ((hcd.2.2.1 j).comp (x θ)
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
          rw [show (fun x' ↦ (Ppert θ).lagrangian x' (y θ) (μ θ) (lam θ)) = fun x' ↦
              (Ppert θ).obj x' (y θ) + (∑ i : ιh, μ θ i * (Ppert θ).lowerEq i x' (y θ)) -
              (∑ j : ιg, lam θ j * (Ppert θ).lowerIneq j x' (y θ)) from
            funext fun x' ↦ (Ppert θ).lagrangian_apply ..]
          exact fderiv_combo _ _ _ (μ θ) (lam θ) (x θ) hfd hhd hgd
      have hμ_ev : ∀ i : ιh, ContinuousAt (fun θ ↦ μ θ i) theta0 := continuousAt_pi.1 hμ_cont
      have hlam_ev : ∀ j : ιg, ContinuousAt (fun θ ↦ lam θ j) theta0 := continuousAt_pi.1 hlam_cont
      have hsum_eq : ContinuousAt (fun θ ↦
          ∑ i : ιh, μ θ i • fderiv ℝ (fun x' ↦ (Ppert θ).lowerEq i x' (y θ)) (x θ)) theta0 :=
        tendsto_finsetSum Finset.univ fun i _ ↦ (hμ_ev i).tendsto.smul (hlowEq_d i).1.tendsto
      have hsum_ineq : ContinuousAt (fun θ ↦
          ∑ j : ιg, lam θ j • fderiv ℝ (fun x' ↦ (Ppert θ).lowerIneq j x' (y θ)) (x θ))
          theta0 :=
        tendsto_finsetSum Finset.univ fun j _ ↦ (hlam_ev j).tendsto.smul (hlowIneq_d j).1.tendsto
      exact ((hobj_d.1.fun_add hsum_eq).fun_sub hsum_ineq).congr (EventuallyEq.symm hev)
    have hw_cone : wStar ∈ P.upperCriticalCone xStar yStar μStar lamStar := by
      refine ⟨fun j ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · have hlim : Tendsto (fun k ↦ fderiv ℝ (fun x' ↦ (Ppert (θs (φ k))).upperEq j x')
            (x (θs (φ k)))) atTop (𝓝 (fderiv ℝ (P.upperEq j) xStar)) := by
          simpa only [Function.comp_def, hP0, hx0] using (hupEq_d j).1.tendsto.comp hθφ
        exact tendsto_nhds_unique (tendsto_clm_apply hlim hw_tend)
          (tendsto_const_nhds.congr fun k ↦ by
            have h0 := (hd_cone (φ k)).1 j
            change (0 : ℝ) = fderiv ℝ (fun x' ↦ (Ppert (θs (φ k))).upperEq j x')
              (x (θs (φ k))) (‖d (φ k)‖⁻¹ • d (φ k))
            rw [map_smul, h0, smul_zero])
      · have hlim : Tendsto (fun k ↦ fderiv ℝ (fun x' ↦ (Ppert (θs (φ k))).upperIneq i x')
            (x (θs (φ k)))) atTop (𝓝 (fderiv ℝ (P.upperIneq i) xStar)) := by
          simpa only [Function.comp_def, hP0, hx0] using (hupIneq_d i).1.tendsto.comp hθφ
        refine le_of_tendsto (tendsto_clm_apply hlim hw_tend) (Eventually.of_forall fun k ↦ ?_)
        have hb := hball₀ ((Metric.mem_ball.1 (hθ_mem (φ k))).trans_le (min_le_left _ _))
        have hle := (hd_cone (φ k)).2.1 i (by simpa [hb.1.2.2.2.1] using hi)
        change (fderiv ℝ (fun x' ↦ (Ppert (θs (φ k))).upperIneq i x') (x (θs (φ k))))
          (‖d (φ k)‖⁻¹ • d (φ k)) ≤ 0
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hle
      · have hlim : Tendsto (fun k ↦ fderiv ℝ (fun x' ↦ (Ppert (θs (φ k))).lagrangian x'
            (y (θs (φ k))) (μ (θs (φ k))) (lam (θs (φ k)))) (x (θs (φ k)))) atTop
            (𝓝 (fderiv ℝ (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar)) := by
          simpa only [Function.comp_def, hP0, hx0, hy0, hμ0, hlam0] using
            hLx_cont.tendsto.comp hθφ
        refine le_of_tendsto (tendsto_clm_apply hlim hw_tend) (Eventually.of_forall fun k ↦ ?_)
        have hle := (hd_cone (φ k)).2.2
        change (fderiv ℝ (fun x' ↦ (Ppert (θs (φ k))).lagrangian x' (y (θs (φ k)))
          (μ (θs (φ k))) (lam (θs (φ k)))) (x (θs (φ k)))) (‖d (φ k)‖⁻¹ • d (φ k)) ≤ 0
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hle
    have hquad_tend : Tendsto (fun k ↦ (w (φ k)).ofLp ⬝ᵥ
        ((Ppert (θs (φ k))).schurReducedHessian α (x (θs (φ k))) (u (θs (φ k))) (v (θs (φ k)))
          (y (θs (φ k))) (μ (θs (φ k))) (lam (θs (φ k))) *ᵥ (w (φ k)).ofLp)) atTop
        (𝓝 (wStar.ofLp ⬝ᵥ (P.schurReducedHessian α xStar uStar vStar yStar μStar lamStar *ᵥ
          wStar.ofLp))) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      have hwi : Tendsto (fun m ↦ (w (φ m)).ofLp i) atTop (𝓝 (wStar.ofLp i)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).tendsto wStar).comp hw_tend
      have hwk : Tendsto (fun m ↦ (w (φ m)).ofLp k) atTop (𝓝 (wStar.ofLp k)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).tendsto wStar).comp hw_tend
      have hSik : Tendsto (fun m ↦ (Ppert (θs (φ m))).schurReducedHessian α
          (x (θs (φ m))) (u (θs (φ m))) (v (θs (φ m))) (y (θs (φ m))) (μ (θs (φ m)))
          (lam (θs (φ m))) i k) atTop
          (𝓝 (P.schurReducedHessian α xStar uStar vStar yStar μStar lamStar i k)) := by
        simpa only [Function.comp_def, hP0, hx0, hy0, hu0, hv0, hμ0, hlam0] using
          (hschur_cont i k).tendsto.comp hθφ
      exact hwi.mul (hSik.mul hwk)
    have hquad_le : wStar.ofLp ⬝ᵥ (P.schurReducedHessian α xStar uStar vStar yStar μStar lamStar *ᵥ
        wStar.ofLp) ≤ 0 := by
      refine le_of_tendsto hquad_tend (Eventually.of_forall fun k ↦ ?_)
      have hb := hball₀ ((Metric.mem_ball.1 (hθ_mem (φ k))).trans_le (min_le_left _ _))
      have hact_eq : (Ppert (θs (φ k))).lowerActiveFinset (x (θs (φ k))) (y (θs (φ k))) = α := by
        ext j; rw [ConstrainedMinimax.mem_lowerActiveFinset_iff, hb.1.2.2.2.2,
          ← P.mem_lowerActiveFinset_iff]
      have hsc_k := hd_le (φ k); rw [hact_eq] at hsc_k
      have hscal : (w (φ k)).ofLp ⬝ᵥ ((Ppert (θs (φ k))).schurReducedHessian α (x (θs (φ k)))
          (u (θs (φ k))) (v (θs (φ k))) (y (θs (φ k))) (μ (θs (φ k))) (lam (θs (φ k))) *ᵥ
          (w (φ k)).ofLp) = (‖d (φ k)‖⁻¹) ^ 2 * ((d (φ k)).ofLp ⬝ᵥ
          ((Ppert (θs (φ k))).schurReducedHessian α (x (θs (φ k))) (u (θs (φ k))) (v (θs (φ k)))
            (y (θs (φ k))) (μ (θs (φ k))) (lam (θs (φ k))) *ᵥ (d (φ k)).ofLp)) := by
        dsimp only [w]
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hscal]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hsc_k
    linarith [hjuc.2.2.2.2 wStar hw_cone hwStar_ne]
  have h_all_nhds : ∀ᶠ θ in 𝓝 theta0,
      ContDiffAt ℝ 1 x θ ∧ ContDiffAt ℝ 1 u θ ∧ ContDiffAt ℝ 1 v θ ∧
      ContDiffAt ℝ 1 y θ ∧ ContDiffAt ℝ 1 μ θ ∧ ContDiffAt ℝ 1 lam θ ∧
      (Ppert θ).HasFullKKT (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
      (Ppert θ).HasUpperJUC (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) ∧
      (Ppert θ).IsLocalMinimax (x θ) (y θ) ∧
      (Ppert θ).upperActive (x θ) = P.upperActive xStar ∧
      (Ppert θ).lowerActive (x θ) (y θ) = P.lowerActive xStar yStar := by
    filter_upwards [hZ_cd_ev, hact_kkt, hup_licq, hlow_juc, hup_ssosc, hcd_pert] with
        θ hcd hact hul hlj hus h2
    have hupper_juc : (Ppert θ).HasUpperJUC (x θ) (u θ) (v θ) (y θ) (μ θ) (lam θ) :=
      ⟨hact.1.1, hul, hact.2.1, hlj, hus⟩
    have hmin : (Ppert θ).IsLocalMinimax (x θ) (y θ) := by
      have hssosc_sc : ∀ d ∈ (Ppert θ).upperCriticalCone (x θ) (y θ) (μ θ) (lam θ), d ≠ 0 →
          ∃ p ∈ (Ppert θ).upperMultiplierSet (x θ) (y θ) (μ θ) (lam θ),
            0 < d.ofLp ⬝ᵥ ((Ppert θ).schurReducedHessian ((Ppert θ).lowerActiveFinset (x θ)
              (y θ)) (x θ) p.1 p.2 (y θ) (μ θ) (lam θ) *ᵥ d.ofLp) := fun d hd hne ↦
        ⟨(u θ, v θ), hact.1.1, hus d hd hne⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hmin⟩ :=
        localMinimax_and_quadraticGrowth_of_upperSSOSC (Ppert θ) hact.1.1.1 hlj.1.1
          h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2 hlj hssosc_sc
      exact hmin
    exact ⟨hcd.1, hcd.2.1, hcd.2.2.1, hcd.2.2.2.1, hcd.2.2.2.2.1, hcd.2.2.2.2.2,
      hact.1, hupper_juc, hmin, hact.2.2.2.1, hact.2.2.2.2⟩
  obtain ⟨rT, hrT, hballT⟩ := Metric.isOpen_iff.1 hT theta0 hthetaT
  obtain ⟨rO1, hrO1, hballO1⟩ := Metric.isOpen_iff.1 hO1 xStar hxO1
  obtain ⟨rO2, hrO2, hballO2⟩ := Metric.isOpen_iff.1 hO2 yStar hyO2
  let ε := min rU (min rO1 rO2)
  have hε : 0 < ε := lt_min hrU (lt_min hrO1 hrO2)
  have hZ_cont : ContinuousAt (fun θ ↦ ((x θ, u θ, v θ), (y θ, μ θ, lam θ))) theta0 :=
    (hx_cont.prodMk (hu_cont.prodMk hv_cont)).prodMk (hy_cont.prodMk (hμ_cont.prodMk hlam_cont))
  have hZ0 : ((x theta0, u theta0, v theta0), (y theta0, μ theta0, lam theta0)) =
      ((xStar, uStar, vStar), (yStar, μStar, lamStar)) := by
    simp [hx0, hu0, hv0, hy0, hμ0, hlam0]
  have hmem_eps : ∀ᶠ θ in 𝓝 theta0,
      ((x θ, u θ, v θ), (y θ, μ θ, lam θ)) ∈
        Metric.ball ((xStar, uStar, vStar), (yStar, μStar, lamStar)) ε :=
    hZ_cont.tendsto.eventually (by rw [hZ0]; exact Metric.ball_mem_nhds _ hε)
  obtain ⟨rA, hrA, hballA⟩ := Metric.eventually_nhds_iff.1 (h_all_nhds.and hmem_eps)
  let δ := min rA (min rU rT)
  refine ⟨δ, lt_min hrA (lt_min hrU hrT), ε, hε,
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hballT,
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hballO1,
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hballO2,
    x, u, v, y, μ, lam, hx0, hu0, hv0, hy0, hμ0, hlam0, fun θ hθ ↦ ?_⟩
  have hθA := hballA (lt_of_lt_of_le (Metric.mem_ball.1 hθ) (min_le_left _ _))
  exact ⟨hθA.2, hθA.1.1, hθA.1.2.1, hθA.1.2.2.1, hθA.1.2.2.2.1, hθA.1.2.2.2.2.1,
    hθA.1.2.2.2.2.2.1, hθA.1.2.2.2.2.2.2.1, hθA.1.2.2.2.2.2.2.2.1, hθA.1.2.2.2.2.2.2.2.2.1,
    hθA.1.2.2.2.2.2.2.2.2.2.1, hθA.1.2.2.2.2.2.2.2.2.2.2,
    fun x' u' v' y' μ' lam' hmem' hkkt' ↦
      huniq θ (Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hθ)
        ((min_le_right _ _).trans (min_le_left _ _))))
        x' u' v' y' μ' lam' (Metric.ball_subset_ball (min_le_left _ _) hmem') hkkt'⟩

end StabilityTheorem

end Papers.arxiv_2111_05680
