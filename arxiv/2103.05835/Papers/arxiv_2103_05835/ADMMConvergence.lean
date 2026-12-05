module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxiang He, Jiayuan Zeng, Shuting Liu,
   Guang Zhang, Xiaofei Qin, Xuedian Zhang, Lele Liu, "Generalized Opinion Dynamics Model for
   Social Trust Networks in Opinion Maximization", arXiv:2103.05835 (v1),
   https://arxiv.org/abs/2103.05835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05835.ADMMFormulation
public import Papers.arxiv_2103_05835.GreedyMaximization
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.FirstOrder.ProximalSplitting.PerturbedKM

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ADMM Convergence & End-to-End Equivalence for GODM Opinion Maximization

Formalization of the convergence and optimality guarantees of Section 4 of Changxiang He et al.,
*Generalized Opinion Dynamics Model for Social Trust Networks in Opinion Maximization*
(`arXiv:2103.05835v1`, `icme2021template.tex`), together with the
end-to-end equivalence across Sections 2, 3, and 4:

1. **Saddle-point and DRS fixed-point existence**: every fixed point of the Douglas–Rachford
   operator `Optimization.drsStep (fun w ↦ (l1RegObj lam w : EReal)) (boxLinearObj g s) (ρ⁻¹)`
   induces an `ADMM.IsAdmmSaddlePoint` and a global minimizer of the penalized box-`ℓ₁` objective;
   conversely, compactness of the opinion box `[a, b]` and the shadow-reflection symmetry yield
   existence of a DRS fixed point and an ADMM saddle point for every `s i ∈ [-1, 1]`, `lam ≥ 0`,
   and `ρ > 0` (without requiring interior qualification).
2. **Strong iterate convergence**: via
   `Optimization.existsUnique_mem_and_tendsto_of_inexact_isAveraged` and continuity of the proximal
   operators, the ADMM iterates `(x k, z k, u k)` converge strongly (`Tendsto`) to
   `(xStar, xStar, uStar)`, where `xStar` globally minimizes
   `boxLinearObj g s x + (l1RegObj lam x : EReal)`.
3. **Ergodic $O(1/N)$ convergence rate**: for the paper's `(x, z)` update ordering, the ergodic
   averages `(ADMM.ergodicAvg x N, ADMM.ergodicAvg z N)` satisfy $O(1/N)$ objective-value and
   consensus-residual bounds.
4. **End-to-end Sections 2–4 synthesis**: combining unique Nash equilibrium (`Model`), Algorithm 1
   global optimality (`GreedyMaximization`), threshold duality (`ADMMFormulation`), and ADMM
   convergence into a single unified theorem.

## Main declarations

- `Papers.«arxiv-2103.05835».isAdmmSaddlePoint_of_isFixedPt_drsStep`
- `Papers.«arxiv-2103.05835».exists_isFixedPt_drsStep_godmADMM`
- `Papers.«arxiv-2103.05835».exists_isAdmmSaddlePoint_godmADMM`
- `Papers.«arxiv-2103.05835».tendsto_godmADMM`
- `Papers.«arxiv-2103.05835».exact_admm_ergodic_rate_godm`
- `Papers.«arxiv-2103.05835».godm_greedy_admm_equivalence_and_convergence`
- `Papers.«arxiv-2103.05835».godmADMMState`
- `Papers.«arxiv-2103.05835».exists_godmADMM_traj`
- `Papers.«arxiv-2103.05835».godm_admm_nonvacuity_witness`

## Source correspondence

- `icme2021template.tex:446-476` (Section 4.3): ADMM consensus splitting, closed-form updates, and
  convergence to the global optimal solution of the internal opinion maximization problem.
- `icme2021template.tex:151-153, 217-476` (Sections 2–4 synthesis): end-to-end equivalence between
  the GODM Nash equilibrium, Algorithm 1 greedy opinion maximization, and ADMM convergence.
-/

public section

namespace Papers.arxiv_2103_05835

open Filter Topology PaperLib
open scoped NNReal

/-! ### Douglas–Rachford Fixed Points and ADMM Saddle Points -/

section SaddleAndDRSExistence

/-- Every fixed point `ζStar` of `Optimization.drsStep (fun w ↦ (l1RegObj lam w : EReal))
(boxLinearObj g s) ⟨ρ⁻¹, _⟩` (`0 ≤ lam`, `0 < ρ`) produces `xStar := TauCeti.proximalMap ... ζStar`
that globally minimizes `boxLinearObj g s x + (l1RegObj lam x : EReal)` and forms an
`ADMM.IsAdmmSaddlePoint` with multiplier `ρ • (ζStar - xStar)`. -/
theorem isAdmmSaddlePoint_of_isFixedPt_drsStep {V : Type*} [Fintype V]
    (g s : V → ℝ) {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {ζStar : EuclideanSpace ℝ V}
    (hfix : Function.IsFixedPt
      (Optimization.drsStep (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
        (boxLinearObj g s) ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩) ζStar) :
    let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
    let xStar : EuclideanSpace ℝ V :=
      TauCeti.proximalMap (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal)) t ζStar
    let uStar : EuclideanSpace ℝ V := ζStar - xStar
    IsMinOn (fun w : EuclideanSpace ℝ V ↦ boxLinearObj g s w + (l1RegObj lam w : EReal))
        Set.univ xStar ∧
      xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧
      ADMM.IsAdmmSaddlePoint (boxLinearObj g s)
        (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 xStar xStar (ρ • uStar) := by
  let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  have ht : 0 < t := Subtype.mk_lt_mk.mpr (inv_pos.mpr hρ)
  let f : EuclideanSpace ℝ V → EReal := fun w ↦ (l1RegObj lam w : EReal)
  let hbox : EuclideanSpace ℝ V → EReal := boxLinearObj g s
  set xStar : EuclideanSpace ℝ V := TauCeti.proximalMap f t ζStar with hxStar_def
  set uStar : EuclideanSpace ℝ V := ζStar - xStar with huStar_def
  have hmin_fg : IsMinOn (fun w ↦ f w + hbox w) Set.univ xStar := by
    rw [hxStar_def]
    exact Optimization.isMinOn_proximalMap_of_isFixedPt_drsStep (H := EuclideanSpace ℝ V)
      (isProper_coe_l1RegObj lam) (convex_epigraph_coe_l1RegObj hlam)
      (lowerSemicontinuous_coe_l1RegObj lam)
      (isProper_boxLinearObj g s) (convex_epigraph_boxLinearObj g s)
      (lowerSemicontinuous_boxLinearObj g s) ht hfix
  have hmin_gf : IsMinOn (fun w ↦ hbox w + f w) Set.univ xStar := by
    intro w hw
    simpa only [add_comm] using hmin_fg hw
  have hx_box : xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
    by_contra hnot
    have hlow_mem : opinionBoxLower s ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
      ⟨le_rfl, opinionBoxLower_le_opinionBoxUpper s⟩
    have hle := hmin_gf (Set.mem_univ (WithLp.toLp 2 (opinionBoxLower s)))
    dsimp only [Set.mem_ofPred_eq, hbox, f] at hle
    rw [boxLinearObj_of_notMem g hnot, boxLinearObj_of_mem g hlow_mem,
      EReal.top_add_coe, ← EReal.coe_add, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hprox_box : TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) = xStar := by
    have hstep : Optimization.drsStep f hbox t ζStar = ζStar := hfix
    rw [Optimization.drsStep_def, ← hxStar_def] at hstep
    change ζStar + TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar = ζStar at hstep
    have hadd : TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar = 0 := by
      have h1 : (ζStar + TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar) - ζStar =
          0 := sub_eq_zero.mpr hstep
      have h2 : (ζStar + TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar) - ζStar =
          TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar := by abel
      rwa [h2] at h1
    exact sub_eq_zero.mp hadd
  have hsub_f : (ρ • uStar) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ V)) f xStar := by
    have hsmul := TauCeti.smul_sub_proximalMap_mem_subdifferential (H := EuclideanSpace ℝ V)
      (isProper_coe_l1RegObj lam) (convex_epigraph_coe_l1RegObj hlam)
      (lowerSemicontinuous_coe_l1RegObj lam) ht ζStar
    rw [← hxStar_def] at hsmul
    have hcoeff : ((t : ℝ)⁻¹ • (ζStar - xStar)) = ρ • uStar := by
      change (ρ⁻¹)⁻¹ • uStar = ρ • uStar
      rw [inv_inv]
    rwa [hcoeff] at hsmul
  have hsub_box : -(ρ • uStar) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ V)) hbox xStar := by
    have hsmul := TauCeti.smul_sub_proximalMap_mem_subdifferential (H := EuclideanSpace ℝ V)
      (isProper_boxLinearObj g s) (convex_epigraph_boxLinearObj g s)
      (lowerSemicontinuous_boxLinearObj g s) ht ((2 : ℝ) • xStar - ζStar)
    rw [hprox_box] at hsmul
    have hcoeff : ((t : ℝ)⁻¹ • (((2 : ℝ) • xStar - ζStar) - xStar)) = -(ρ • uStar) := by
      change (ρ⁻¹)⁻¹ • (((2 : ℝ) • xStar - ζStar) - xStar) = -(ρ • uStar)
      rw [inv_inv, huStar_def, two_smul, ← smul_neg]
      congr 1
      abel
    rwa [hcoeff] at hsmul
  refine ⟨hmin_gf, hx_box, ?_⟩
  change ADMM.IsAdmmSaddlePoint hbox f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 xStar xStar (ρ • uStar)
  rw [ADMM.isAdmmSaddlePoint_iff]
  simp only [ContinuousLinearMap.id_apply, neg_apply, add_neg_cancel, sub_self, sub_zero,
    ADMM.admmLagrangian_def, inner_zero_right, EReal.coe_zero, add_zero]
  refine ⟨fun _ ↦ le_rfl, fun y w ↦ ?_⟩
  have hf_ineq : f xStar + ((inner ℝ (ρ • uStar) (w - xStar) : ℝ) : EReal) ≤ f w := by
    have h := ((TauCeti.mem_subdifferential_iff _).mp hsub_f).2.2 w
    rwa [innerₗ_apply_apply, real_inner_comm] at h
  have hbox_ineq : hbox xStar + ((inner ℝ (-(ρ • uStar)) (y - xStar) : ℝ) : EReal) ≤ hbox y := by
    have h := ((TauCeti.mem_subdifferential_iff _).mp hsub_box).2.2 y
    rwa [innerₗ_apply_apply, real_inner_comm] at h
  by_cases hy : y.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)
  · have hbox_x : hbox xStar = ((-g ⬝ᵥ xStar.ofLp : ℝ) : EReal) := boxLinearObj_of_mem g hx_box
    have hbox_y : hbox y = ((-g ⬝ᵥ y.ofLp : ℝ) : EReal) := boxLinearObj_of_mem g hy
    rw [hbox_x, hbox_y, ← EReal.coe_add, EReal.coe_le_coe_iff] at hbox_ineq
    dsimp only [f] at hf_ineq ⊢
    rw [hbox_x, hbox_y, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hf_ineq
    have h_inner_sum : inner ℝ (ρ • uStar) (w - xStar) + inner ℝ (-(ρ • uStar)) (y - xStar) =
        -inner ℝ (ρ • uStar) (y + -w) := by
      rw [inner_neg_left, inner_sub_right, inner_sub_right, inner_add_right, inner_neg_right]
      ring
    linarith
  · dsimp only [hbox, f]
    rw [boxLinearObj_of_notMem g hy, EReal.top_add_coe, EReal.top_add_coe]
    exact le_top

/-- **Existence of a Douglas–Rachford fixed point**: for every `g : V → ℝ`, `s : V → ℝ` with
`s i ∈ [-1, 1]`, `0 ≤ lam`, and `0 < ρ`, the DRS operator
`Optimization.drsStep (fun w ↦ (l1RegObj lam w : EReal)) (boxLinearObj g s) ⟨ρ⁻¹, _⟩` has a fixed
point (without requiring interior qualification, so boundary opinions `s i = ±1` are covered). -/
theorem exists_isFixedPt_drsStep_godmADMM {V : Type*} [Fintype V]
    (g : V → ℝ) {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) :
    ∃ ζStar : EuclideanSpace ℝ V,
      Function.IsFixedPt
        (Optimization.drsStep (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
          (boxLinearObj g s) ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩) ζStar := by
  let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  have ht : 0 < t := Subtype.mk_lt_mk.mpr (inv_pos.mpr hρ)
  let f : EuclideanSpace ℝ V → EReal := fun w ↦ (l1RegObj lam w : EReal)
  let hbox : EuclideanSpace ℝ V → EReal := boxLinearObj g s
  let B : Set (EuclideanSpace ℝ V) :=
    Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s))
  have hB_ne : B.Nonempty := ⟨0, zero_mem_opinionBox_iff.mpr hs⟩
  have hB_comp : IsCompact B := by
    have himg : Set.image (WithLp.toLp 2)
        (Set.Icc (opinionBoxLower s) (opinionBoxUpper s)) = B := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hw
        exact ⟨w.ofLp, hw, rfl⟩
    rw [← himg]
    exact (isCompact_Icc (a := opinionBoxLower s) (b := opinionBoxUpper s)).image
      (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ))
  let obj : EuclideanSpace ℝ V → ℝ := fun w ↦ -g ⬝ᵥ w.ofLp + l1RegObj lam w
  have hobj_cont : Continuous obj := by
    classical
    have hlin : Continuous (fun w : EuclideanSpace ℝ V ↦ -g ⬝ᵥ w.ofLp) := by
      simp only [dotProduct]
      induction (Finset.univ : Finset V) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (continuous_const.mul ((continuous_apply i).comp
          (PiLp.continuous_ofLp 2 (fun _ : V ↦ ℝ)))).add ih
    exact hlin.add (continuous_l1RegObj lam)
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hB_comp.exists_isMinOn hB_ne hobj_cont.continuousOn
  have hmin_univ : IsMinOn (fun w ↦ hbox w + (l1RegObj lam w : EReal)) Set.univ xStar := by
    intro w _
    dsimp only [Set.mem_ofPred_eq, hbox]
    by_cases hw : w.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)
    · have hwB : w ∈ B := hw
      rw [boxLinearObj_of_mem g hxStar_mem, boxLinearObj_of_mem g hw,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hxStar_min hwB
    · rw [boxLinearObj_of_notMem g hw, EReal.top_add_coe]
      exact le_top
  obtain ⟨ηStar, hη_fix, hη_prox⟩ :=
    Optimization.exists_isFixedPt_drsStep_of_isMinOn_coe (H := EuclideanSpace ℝ V)
      (isProper_boxLinearObj g s) (convex_epigraph_boxLinearObj g s)
      (lowerSemicontinuous_boxLinearObj g s)
      (convexOn_l1RegObj hlam) (continuous_l1RegObj lam) ht hmin_univ
  refine ⟨(2 : ℝ) • xStar - ηStar, ?_⟩
  have hstep_η : Optimization.drsStep hbox f t ηStar = ηStar := hη_fix
  rw [Optimization.drsStep_def, hη_prox] at hstep_η
  have hf_prox : TauCeti.proximalMap f t ((2 : ℝ) • xStar - ηStar) = xStar := by
    have h1 : (ηStar + TauCeti.proximalMap f t ((2 : ℝ) • xStar - ηStar) - xStar) - ηStar = 0 :=
      sub_eq_zero.mpr hstep_η
    have h2 : (ηStar + TauCeti.proximalMap f t ((2 : ℝ) • xStar - ηStar) - xStar) - ηStar =
        TauCeti.proximalMap f t ((2 : ℝ) • xStar - ηStar) - xStar := by abel
    rw [h2] at h1
    exact sub_eq_zero.mp h1
  change Optimization.drsStep f hbox t ((2 : ℝ) • xStar - ηStar) = (2 : ℝ) • xStar - ηStar
  rw [Optimization.drsStep_def, hf_prox]
  have hrefl : (2 : ℝ) • xStar - ((2 : ℝ) • xStar - ηStar) = ηStar := by
    rw [two_smul]
    abel
  rw [hrefl, hη_prox, two_smul]
  abel

/-- **Existence of an ADMM saddle point**: for every `g : V → ℝ`, `s : V → ℝ` with
`s i ∈ [-1, 1]`, `0 ≤ lam`, and `0 < ρ`, there exists an `ADMM.IsAdmmSaddlePoint`
`(xStar, xStar, lamStar)` with `xStar` globally minimizing
`boxLinearObj g s x + (l1RegObj lam x : EReal)`. -/
theorem exists_isAdmmSaddlePoint_godmADMM {V : Type*} [Fintype V]
    (g : V → ℝ) {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) :
    ∃ (xStar lamStar : EuclideanSpace ℝ V),
      IsMinOn (fun w : EuclideanSpace ℝ V ↦ boxLinearObj g s w + (l1RegObj lam w : EReal))
          Set.univ xStar ∧
        xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧
        ADMM.IsAdmmSaddlePoint (boxLinearObj g s)
          (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 xStar xStar lamStar := by
  obtain ⟨ζStar, hfix⟩ := exists_isFixedPt_drsStep_godmADMM g hs hlam hρ
  obtain ⟨hmin, hbox, hsad⟩ := isAdmmSaddlePoint_of_isFixedPt_drsStep g s hlam hρ hfix
  exact ⟨_, _, hmin, hbox, hsad⟩

end SaddleAndDRSExistence

/-! ### Full-Sequence Strong Convergence and Ergodic $O(1/N)$ Rate -/

section ADMMConvergenceTheorems

/-- Strong convergence of the box-`ℓ₁` ADMM iteration: for any `s i ∈ [-1, 1]`, `0 ≤ lam`, `0 < ρ`,
and any initialization `(z 0, u 0)`, the sequence
- `x (k + 1) = admmXStep g s ρ (z k) (u k)`,
- `z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k)`,
- `u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)`
converges strongly (`Tendsto`) in `EuclideanSpace ℝ V` (`x k → xStar`, `z k → xStar`,
`u k → uStar`) to a global minimizer `xStar` of
`boxLinearObj g s x + (l1RegObj lam x : EReal)` and saddle point `(xStar, xStar, ρ • uStar)`. -/
theorem tendsto_godmADMM {V : Type*} [Fintype V]
    (g : V → ℝ) {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {x z u : ℕ → EuclideanSpace ℝ V}
    (hx : ∀ k, x (k + 1) = admmXStep g s ρ (z k) (u k))
    (hz : ∀ k, z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k))
    (hu : ∀ k, u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)) :
    ∃ (xStar uStar : EuclideanSpace ℝ V),
      IsMinOn (fun w : EuclideanSpace ℝ V ↦ boxLinearObj g s w + (l1RegObj lam w : EReal))
          Set.univ xStar ∧
        xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧
        ADMM.IsAdmmSaddlePoint (boxLinearObj g s)
          (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 xStar xStar (ρ • uStar) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        Tendsto z atTop (𝓝 xStar) ∧
        Tendsto u atTop (𝓝 uStar) := by
  let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  have ht : 0 < t := Subtype.mk_lt_mk.mpr (inv_pos.mpr hρ)
  let f : EuclideanSpace ℝ V → EReal := fun w ↦ (l1RegObj lam w : EReal)
  let hbox : EuclideanSpace ℝ V → EReal := boxLinearObj g s
  let T : EuclideanSpace ℝ V → EuclideanSpace ℝ V := Optimization.drsStep f hbox t
  have hT_avg := Optimization.isAveraged_drsStep (H := EuclideanSpace ℝ V)
    (isProper_coe_l1RegObj lam) (convex_epigraph_coe_l1RegObj hlam)
    (lowerSemicontinuous_coe_l1RegObj lam)
    (isProper_boxLinearObj g s) (convex_epigraph_boxLinearObj g s)
    (lowerSemicontinuous_boxLinearObj g s) ht
  have hfix_ne : (Function.fixedPoints T).Nonempty := by
    obtain ⟨ζ₀, hζ₀⟩ := exists_isFixedPt_drsStep_godmADMM g hs hlam hρ
    exact ⟨ζ₀, hζ₀⟩
  let ζ : ℕ → EuclideanSpace ℝ V := fun k ↦ x (k + 1) + u k
  have hζ_step : ∀ k, ζ (k + 1) = T (ζ k) + 0 := fun k ↦ by
    rw [add_zero]
    exact admmShadow_succ_eq_drsStep g s hlam hρ hx hz hu k
  obtain ⟨ζStar, ⟨hζStar_fix, hζ_tendsto⟩, _⟩ :=
    Optimization.existsUnique_mem_and_tendsto_of_inexact_isAveraged (H := EuclideanSpace ℝ V)
      hT_avg hfix_ne hζ_step (by simp)
  set xStar : EuclideanSpace ℝ V := TauCeti.proximalMap f t ζStar with hxStar_def
  set uStar : EuclideanSpace ℝ V := ζStar - xStar with huStar_def
  obtain ⟨hmin, hbox_mem, hsad⟩ := by
    have hpack := isAdmmSaddlePoint_of_isFixedPt_drsStep g s hlam hρ hζStar_fix
    dsimp only at hpack
    change IsMinOn _ Set.univ (TauCeti.proximalMap f t ζStar) ∧
      (TauCeti.proximalMap f t ζStar).ofLp ∈ _ ∧
      ADMM.IsAdmmSaddlePoint _ _ _ _ _ (TauCeti.proximalMap f t ζStar)
        (TauCeti.proximalMap f t ζStar) (ρ • (ζStar - TauCeti.proximalMap f t ζStar)) at hpack
    rw [← hxStar_def, ← huStar_def] at hpack
    exact hpack
  have hprox_f_cont : Continuous (TauCeti.proximalMap f t) :=
    (TauCeti.lipschitzWith_proximalMap (H := EuclideanSpace ℝ V)
      (isProper_coe_l1RegObj lam) (convex_epigraph_coe_l1RegObj hlam)
      (lowerSemicontinuous_coe_l1RegObj lam) ht).continuous
  have hz_succ : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 xStar) := by
    have heq : (fun k ↦ z (k + 1)) = fun k ↦ TauCeti.proximalMap f t (ζ k) := by
      funext k
      rw [hz k]
      exact (proximalMap_l1RegObj_eq_admmZStep hlam hρ (x (k + 1)) (u k)).symm
    rw [heq, hxStar_def]
    exact (hprox_f_cont.tendsto ζStar).comp hζ_tendsto
  have hz_tendsto : Tendsto z atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hz_succ
  have hu_succ : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 uStar) := by
    have heq : (fun k ↦ u (k + 1)) = fun k ↦ ζ k - z (k + 1) := by
      funext k
      rw [hu k, admmUStep_def]
      dsimp only [ζ]
      abel
    rw [heq, huStar_def]
    exact hζ_tendsto.sub hz_succ
  have hu_tendsto : Tendsto u atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hu_succ
  have hprox_box_cont : Continuous (TauCeti.proximalMap hbox t) :=
    (TauCeti.lipschitzWith_proximalMap (H := EuclideanSpace ℝ V)
      (isProper_boxLinearObj g s) (convex_epigraph_boxLinearObj g s)
      (lowerSemicontinuous_boxLinearObj g s) ht).continuous
  have hx_succ : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) := by
    have heq : (fun k ↦ x (k + 1)) = fun k ↦ TauCeti.proximalMap hbox t (z k - u k) := by
      funext k
      rw [hx k]
      exact (proximalMap_boxLinearObj_eq_admmXStep g s hρ (z k) (u k)).symm
    have hxrefl : xStar = TauCeti.proximalMap hbox t (xStar - uStar) := by
      have hstep : T ζStar = ζStar := hζStar_fix
      dsimp only [T] at hstep
      rw [Optimization.drsStep_def, ← hxStar_def] at hstep
      change ζStar + TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar = ζStar at hstep
      have h1 : TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar = 0 := by
        have hsub : (ζStar + TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar) -
            ζStar = 0 := sub_eq_zero.mpr hstep
        have hab : (ζStar + TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar) -
            ζStar = TauCeti.proximalMap hbox t ((2 : ℝ) • xStar - ζStar) - xStar := by abel
        rwa [hab] at hsub
      have h2 : (2 : ℝ) • xStar - ζStar = xStar - uStar := by
        rw [huStar_def, two_smul]
        abel
      rw [← h2]
      exact (sub_eq_zero.mp h1).symm
    rw [heq, hxrefl]
    exact (hprox_box_cont.tendsto (xStar - uStar)).comp (hz_tendsto.sub hu_tendsto)
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hx_succ
  exact ⟨xStar, uStar, hmin, hbox_mem, hsad, hx_tendsto, hz_tendsto, hu_tendsto⟩

/-- Ergodic $O(1/N)$ convergence rate in the `(x, z)` update order: for any ADMM trajectory
`x (k + 1) = admmXStep g s ρ (z k) (u k)`, `z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k)`,
`u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)` (`0 ≤ lam`, `0 < ρ`) and any saddle point
`(xStar, xStar, ρ • uStar)`, the ergodic averages `(ADMM.ergodicAvg x N, ADMM.ergodicAvg z N)`
(`0 < N`) stay box-feasible and satisfy $O(1/N)$ consensus-residual and objective-gap bounds. -/
theorem exact_admm_ergodic_rate_godm {V : Type*} [Fintype V]
    (g s : V → ℝ) {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {x z u : ℕ → EuclideanSpace ℝ V}
    (hx : ∀ k, x (k + 1) = admmXStep g s ρ (z k) (u k))
    (hz : ∀ k, z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k))
    (hu : ∀ k, u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k))
    {xStar uStar : EuclideanSpace ℝ V}
    (hsad : ADMM.IsAdmmSaddlePoint (boxLinearObj g s)
      (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 xStar xStar (ρ • uStar))
    {N : ℕ} (hN : 0 < N) :
    let xBar := ADMM.ergodicAvg x N
    let zBar := ADMM.ergodicAvg z N
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2
    xBar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧
      ‖xBar - zBar‖ ≤ D₀Plus / (N : ℝ) ∧
      |(-g ⬝ᵥ xBar.ofLp + l1RegObj lam zBar) -
          (-g ⬝ᵥ xStar.ofLp + l1RegObj lam xStar)| ≤
        (D₀ + ‖ρ • uStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  have hxStar_box : xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
    by_contra hnot
    have hlow_mem : opinionBoxLower s ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
      ⟨le_rfl, opinionBoxLower_le_opinionBoxUpper s⟩
    have hle := ((ADMM.isAdmmSaddlePoint_iff.mp hsad).2
      (WithLp.toLp 2 (opinionBoxLower s)) xStar)
    simp only [ContinuousLinearMap.id_apply, neg_apply, add_neg_cancel, sub_self,
      ADMM.admmLagrangian_def, inner_zero_right, EReal.coe_zero, add_zero] at hle
    rw [boxLinearObj_of_notMem g hnot, boxLinearObj_of_mem g hlow_mem,
      EReal.top_add_coe, ← EReal.coe_add, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hx_mem_all : ∀ k, (x (k + 1)).ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
    fun k ↦ by
      rw [hx k]
      exact admmXStep_mem_opinionBox g s ρ (z k) (u k)
  have hxBar_box :
      (ADMM.ergodicAvg x N).ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
    have hconv : Convex ℝ
        (Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s))) :=
      (convex_Icc (opinionBoxLower s) (opinionBoxUpper s)).linear_preimage
        (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap
    exact ADMM.ergodicAvg_mem_of_convex hconv hN fun k _ ↦ hx_mem_all k
  have hstep_var : ∀ μ : EuclideanSpace ℝ V, ∀ k : ℕ,
      (-g ⬝ᵥ (x (k + 1)).ofLp - (-g ⬝ᵥ xStar.ofLp)) +
          (l1RegObj lam (z (k + 1)) - l1RegObj lam xStar) +
          inner ℝ μ (x (k + 1) - z (k + 1)) ≤
        ((1 / (2 * ρ)) * ‖ρ • u k - μ‖ ^ 2 + (ρ / 2) * ‖z k - xStar‖ ^ 2) -
          ((1 / (2 * ρ)) * ‖ρ • u (k + 1) - μ‖ ^ 2 + (ρ / 2) * ‖z (k + 1) - xStar‖ ^ 2) := by
    intro μ k
    have hx_sub := ADMM.subgrad_of_isAdmmZMin hρ (convex_epigraph_boxLinearObj g s)
      (boxLinearObj_ne_bot g s) ((isAdmmZMin_boxLinearObj_iff_eq_admmXStep hρ (z k) (u k)
        (x (k + 1))).mpr (hx k)) (w := xStar)
      (by rw [boxLinearObj_of_mem g hxStar_box]; exact EReal.coe_ne_top _)
    have hz_sub := ADMM.subgrad_of_isAdmmXMin hρ (convexOn_l1RegObj hlam)
      ((isAdmmXMin_l1RegObj_iff_eq_admmZStep hρ hlam (x (k + 1)) (u k)
        (z (k + 1))).mpr (hz k)) xStar
    simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero] at hx_sub hz_sub
    rw [boxLinearObj_of_mem g (hx_mem_all k), boxLinearObj_of_mem g hxStar_box,
      EReal.toReal_coe, EReal.toReal_coe] at hx_sub
    have hu_eq : u (k + 1) = u k + x (k + 1) - z (k + 1) := by
      rw [hu k, admmUStep_def]
    have hlam_x : ρ • u k + ρ • (-z k + x (k + 1)) =
        ρ • u (k + 1) + ρ • (z (k + 1) - z k) := by
      rw [hu_eq, ← smul_add, ← smul_add]
      congr 1
      abel
    have hlam_z : ρ • u k + ρ • (-z (k + 1) + x (k + 1)) = ρ • u (k + 1) := by
      rw [hu_eq, ← smul_add]
      congr 1
      abel
    rw [hlam_x] at hx_sub
    rw [hlam_z, inner_neg_right, ← inner_neg_left] at hz_sub
    have hsum : (-g ⬝ᵥ (x (k + 1)).ofLp - (-g ⬝ᵥ xStar.ofLp)) +
        (l1RegObj lam (z (k + 1)) - l1RegObj lam xStar) +
        inner ℝ μ (x (k + 1) - z (k + 1)) ≤
        inner ℝ (ρ • u (k + 1) + ρ • (z (k + 1) - z k)) (xStar - x (k + 1)) +
          inner ℝ (-(ρ • u (k + 1))) (xStar - z (k + 1)) +
          inner ℝ μ (x (k + 1) - z (k + 1)) := by
      linarith
    have hres : x (k + 1) - z (k + 1) = u (k + 1) - u k := by
      rw [hu_eq]
      abel
    have hquad_u : ‖ρ • u k - μ‖ ^ 2 - ‖ρ • u (k + 1) - μ‖ ^ 2 =
        2 * ρ * inner ℝ (ρ • u (k + 1) - μ) (u k - u (k + 1)) +
          ρ ^ 2 * ‖u (k + 1) - u k‖ ^ 2 := by
      have hdiff : ρ • u k - μ = (ρ • u (k + 1) - μ) + ρ • (u k - u (k + 1)) := by
        rw [smul_sub]
        abel
      rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hρ.le, real_inner_smul_right,
        norm_sub_rev (u k) (u (k + 1))]
      ring
    have hquad_z : ‖z k - xStar‖ ^ 2 - ‖z (k + 1) - xStar‖ ^ 2 =
        2 * inner ℝ (z (k + 1) - xStar) (z k - z (k + 1)) + ‖z (k + 1) - z k‖ ^ 2 := by
      have hdiff : z k - xStar = (z (k + 1) - xStar) + (z k - z (k + 1)) := by abel
      rw [hdiff, norm_add_sq_real, norm_sub_rev (z k) (z (k + 1))]
      ring
    have halg : inner ℝ (ρ • u (k + 1) + ρ • (z (k + 1) - z k)) (xStar - x (k + 1)) +
        inner ℝ (-(ρ • u (k + 1))) (xStar - z (k + 1)) +
        inner ℝ μ (x (k + 1) - z (k + 1)) ≤
        ((1 / (2 * ρ)) * ‖ρ • u k - μ‖ ^ 2 + (ρ / 2) * ‖z k - xStar‖ ^ 2) -
          ((1 / (2 * ρ)) * ‖ρ • u (k + 1) - μ‖ ^ 2 + (ρ / 2) * ‖z (k + 1) - xStar‖ ^ 2) := by
      rw [add_sub_add_comm, ← mul_sub, ← mul_sub, hquad_u, hquad_z,
        inner_add_left, inner_neg_left]
      have h_split : inner ℝ (ρ • u (k + 1)) (xStar - x (k + 1)) -
          inner ℝ (ρ • u (k + 1)) (xStar - z (k + 1)) + inner ℝ μ (x (k + 1) - z (k + 1)) =
          inner ℝ (ρ • u (k + 1) - μ) (u k - u (k + 1)) := by
        have h1 : (xStar - x (k + 1)) - (xStar - z (k + 1)) = u k - u (k + 1) := by
          rw [hu_eq]
          abel
        have h2 : x (k + 1) - z (k + 1) = -(u k - u (k + 1)) := by
          rw [hu_eq]
          abel
        rw [← inner_sub_right, h1, h2, inner_neg_right, inner_sub_left]
        ring
      have h_cross : inner ℝ (z (k + 1) - z k) (xStar - x (k + 1)) -
          inner ℝ (z (k + 1) - xStar) (z k - z (k + 1)) =
          inner ℝ (z (k + 1) - z k) (z (k + 1) - x (k + 1)) := by
        have h1 : z k - z (k + 1) = -(z (k + 1) - z k) := by abel
        have h2 : (xStar - x (k + 1)) + (z (k + 1) - xStar) = z (k + 1) - x (k + 1) := by abel
        have hcomm : inner ℝ (z (k + 1) - xStar) (z (k + 1) - z k) =
            inner ℝ (z (k + 1) - z k) (z (k + 1) - xStar) := real_inner_comm _ _
        rw [h1, inner_neg_right, sub_neg_eq_add, hcomm, ← inner_add_right, h2]
      have h_smul_z : inner ℝ (ρ • (z (k + 1) - z k)) (xStar - x (k + 1)) =
          ρ * inner ℝ (z (k + 1) - z k) (xStar - x (k + 1)) :=
        real_inner_smul_left _ _ _
      have h_sq : 0 ≤ (ρ / 2) * ‖(z (k + 1) - z k) - (z (k + 1) - x (k + 1))‖ ^ 2 := by
        positivity
      rw [norm_sub_sq_real] at h_sq
      have h_norm_eq : ‖z (k + 1) - x (k + 1)‖ ^ 2 = ‖u (k + 1) - u k‖ ^ 2 := by
        rw [← neg_sub (x (k + 1)) (z (k + 1)), hres, norm_neg]
      have hcoeff1 : (1 / (2 * ρ)) * (2 * ρ) = 1 := by field_simp [hρ.ne']
      have hcoeff2 : (1 / (2 * ρ)) * ρ ^ 2 = ρ / 2 := by field_simp [hρ.ne']
      nlinarith
    exact hsum.trans halg
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have herg_le : ∀ μ : EuclideanSpace ℝ V,
      (-g ⬝ᵥ (ADMM.ergodicAvg x N).ofLp + l1RegObj lam (ADMM.ergodicAvg z N)) -
          (-g ⬝ᵥ xStar.ofLp + l1RegObj lam xStar) +
          inner ℝ μ (ADMM.ergodicAvg x N - ADMM.ergodicAvg z N) ≤
        ((1 / (2 * ρ)) * ‖ρ • u 0 - μ‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ) := by
    intro μ
    set φ : ℕ → ℝ := fun k ↦
      (1 / (2 * ρ)) * ‖ρ • u k - μ‖ ^ 2 + (ρ / 2) * ‖z k - xStar‖ ^ 2
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep_var μ k
    rw [Finset.sum_range_sub' φ N] at hsum
    have hφN : 0 ≤ φ N := by dsimp only [φ]; positivity
    have hlin_x : -g ⬝ᵥ (ADMM.ergodicAvg x N).ofLp =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (-g ⬝ᵥ (x (k + 1)).ofLp) := by
      rw [ADMM.ergodicAvg_def]
      simp only [dotProduct, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hl1_jens : l1RegObj lam (ADMM.ergodicAvg z N) ≤
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, l1RegObj lam (z (k + 1)) :=
      ADMM.convexOn_eval_ergodicAvg (convexOn_l1RegObj hlam) hN fun _ _ ↦ Set.mem_univ _
    have hinner_avg : inner ℝ μ (ADMM.ergodicAvg x N - ADMM.ergodicAvg z N) =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, inner ℝ μ (x (k + 1) - z (k + 1)) := by
      rw [ADMM.ergodicAvg_def, ADMM.ergodicAvg_def, ← smul_sub, inner_smul_right,
        ← Finset.sum_sub_distrib, inner_sum]
    have havg_sum :
        (-g ⬝ᵥ (ADMM.ergodicAvg x N).ofLp + l1RegObj lam (ADMM.ergodicAvg z N)) -
            (-g ⬝ᵥ xStar.ofLp + l1RegObj lam xStar) +
            inner ℝ μ (ADMM.ergodicAvg x N - ADMM.ergodicAvg z N) ≤
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ((-g ⬝ᵥ (x (k + 1)).ofLp - (-g ⬝ᵥ xStar.ofLp)) +
              (l1RegObj lam (z (k + 1)) - l1RegObj lam xStar) +
              inner ℝ μ (x (k + 1) - z (k + 1))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add, mul_sub, mul_sub,
        inv_mul_cancel_left₀ hN_pos.ne', inv_mul_cancel_left₀ hN_pos.ne', hlin_x, hinner_avg]
      linarith
    rw [div_eq_inv_mul]
    exact havg_sum.trans
      (mul_le_mul_of_nonneg_left (hsum.trans (sub_le_self _ hφN)) (inv_nonneg.mpr hN_pos.le))
  have hsad_lower : ∀ y w : EuclideanSpace ℝ V,
      y.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) →
      (-g ⬝ᵥ xStar.ofLp + l1RegObj lam xStar) ≤
        (-g ⬝ᵥ y.ofLp + l1RegObj lam w) + inner ℝ (ρ • uStar) (y - w) := by
    intro y w hy
    have hle := (ADMM.isAdmmSaddlePoint_iff.mp hsad).2 y w
    simp only [ContinuousLinearMap.id_apply, neg_apply, add_neg_cancel, sub_self, sub_zero,
      ADMM.admmLagrangian_def, inner_zero_right, EReal.coe_zero, add_zero] at hle
    rw [boxLinearObj_of_mem g hxStar_box, boxLinearObj_of_mem g hy,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have h_neg_w : y + -w = y - w := sub_eq_add_neg y w
    rwa [h_neg_w] at hle
  set rBar := ADMM.ergodicAvg x N - ADMM.ergodicAvg z N
  have hres_bound : ‖rBar‖ ≤
      ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2) /
        (N : ℝ) := by
    by_cases hr0 : rBar = 0
    · rw [hr0, norm_zero]
      positivity
    · have hr_pos : 0 < ‖rBar‖ := norm_pos_iff.mpr hr0
      let μ := ρ • uStar + (‖rBar‖⁻¹) • rBar
      have hμ_diff : ‖ρ • u 0 - μ‖ ≤ ‖ρ • u 0 - ρ • uStar‖ + 1 := by
        have hsub : ρ • u 0 - μ = (ρ • u 0 - ρ • uStar) - (‖rBar‖⁻¹) • rBar := by
          dsimp only [μ]
          abel
        rw [hsub]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have h1 := herg_le μ
      have h2 := hsad_lower (ADMM.ergodicAvg x N) (ADMM.ergodicAvg z N) hxBar_box
      have hinner_split : inner ℝ μ rBar = inner ℝ (ρ • uStar) rBar + ‖rBar‖ := by
        dsimp only [μ]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          sq, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      have hsq_le : ‖ρ • u 0 - μ‖ ^ 2 ≤ (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 := by
        nlinarith [norm_nonneg (ρ • u 0 - μ), norm_nonneg (ρ • u 0 - ρ • uStar)]
      have hdiv_le : ((1 / (2 * ρ)) * ‖ρ • u 0 - μ‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ) ≤
          ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2) /
            (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        have hc : 0 ≤ 1 / (2 * ρ) := by positivity
        nlinarith
      dsimp only [rBar] at hinner_split ⊢
      linarith
  have hobj_upper : (-g ⬝ᵥ (ADMM.ergodicAvg x N).ofLp + l1RegObj lam (ADMM.ergodicAvg z N)) -
      (-g ⬝ᵥ xStar.ofLp + l1RegObj lam xStar) ≤
      ((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2 +
        ‖ρ • uStar‖ *
          ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
            (ρ / 2) * ‖z 0 - xStar‖ ^ 2)) / (N : ℝ) := by
    have h1 := herg_le (ρ • uStar)
    have hcs : -inner ℝ (ρ • uStar) rBar ≤ ‖ρ • uStar‖ * ‖rBar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hmul : ‖ρ • uStar‖ * ‖rBar‖ ≤ ‖ρ • uStar‖ *
        (((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
          (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hres_bound (norm_nonneg _)
    have hadd_div :
        ((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ) +
          ‖ρ • uStar‖ *
            (((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
              (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ)) =
        ((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2 +
          ‖ρ • uStar‖ *
            ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
              (ρ / 2) * ‖z 0 - xStar‖ ^ 2)) / (N : ℝ) := by
      ring
    dsimp only [rBar] at hcs hmul
    linarith
  have hobj_lower : -(((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 +
      (ρ / 2) * ‖z 0 - xStar‖ ^ 2 +
      ‖ρ • uStar‖ *
        ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
          (ρ / 2) * ‖z 0 - xStar‖ ^ 2)) / (N : ℝ)) ≤
      (-g ⬝ᵥ (ADMM.ergodicAvg x N).ofLp + l1RegObj lam (ADMM.ergodicAvg z N)) -
        (-g ⬝ᵥ xStar.ofLp + l1RegObj lam xStar) := by
    have h2 := hsad_lower (ADMM.ergodicAvg x N) (ADMM.ergodicAvg z N) hxBar_box
    have hcs : inner ℝ (ρ • uStar) rBar ≤ ‖ρ • uStar‖ * ‖rBar‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hmul : ‖ρ • uStar‖ * ‖rBar‖ ≤ ‖ρ • uStar‖ *
        (((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
          (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hres_bound (norm_nonneg _)
    have hD₀_nn : 0 ≤ ((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 +
        (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ) := by positivity
    have hadd_div :
        ((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ) +
          ‖ρ • uStar‖ *
            (((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
              (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (N : ℝ)) =
        ((1 / (2 * ρ)) * ‖ρ • u 0 - ρ • uStar‖ ^ 2 + (ρ / 2) * ‖z 0 - xStar‖ ^ 2 +
          ‖ρ • uStar‖ *
            ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
              (ρ / 2) * ‖z 0 - xStar‖ ^ 2)) / (N : ℝ) := by
      ring
    dsimp only [rBar] at hcs hmul
    linarith
  exact ⟨hxBar_box, hres_bound, abs_le.mpr ⟨hobj_lower, hobj_upper⟩⟩

end ADMMConvergenceTheorems

/-! ### End-to-End Equivalence of Greedy Maximization and ADMM Convergence -/

section EndToEndMainTheorem

/-- End-to-end GODM opinion maximization theorem: on any loopless social trust network `(A, α)`
with `0 < α i ≤ 1`, internal opinions `s i ∈ [-1, 1]`, and budget `0 ≤ μ`:
1. `godmEqOpinion A α s` is the unique Nash equilibrium of the GODM consensus game;
2. The greedy modification `ΔsStar := greedyOpinionMod A α s μ` is feasible and globally maximizes
   `overallOpinion A α (s + Δs)` over all feasible `Δs`;
3. There exists a critical Lagrange threshold `lam ≥ 0` such that `WithLp.toLp 2 ΔsStar` globally
   minimizes `boxLinearObj (contribIndex A α) s x + (l1RegObj lam x : EReal)`;
4. For every ADMM penalty `ρ > 0` and initialization `(z 0, u 0)`, the ADMM iterates
   `(x k, z k, u k)` converge strongly (`Tendsto`) to `(xStar, xStar, uStar)` where `xStar`
   globally minimizes `boxLinearObj (contribIndex A α) s x + (l1RegObj lam x : EReal)` and attains
   the exact same optimal penalized objective value as `ΔsStar`. -/
theorem godm_greedy_admm_equivalence_and_convergence {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hloop : (trustDigraph A).IsLoopless)
    {α : V → ℝ} (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1)
    {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ)
    {x z u : ℕ → EuclideanSpace ℝ V}
    (hx : ∀ k, x (k + 1) = admmXStep (contribIndex A α) s ρ (z k) (u k))
    (hz : ∀ k, z (k + 1) = admmZStep (exists_threshold_greedyOpinionMod A α hs hμ).choose
      ρ (x (k + 1)) (u k))
    (hu : ∀ k, u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)) :
    let ΔsStar := greedyOpinionMod A α s μ
    let lam := (exists_threshold_greedyOpinionMod A α hs hμ).choose
    (∃! zEq : V → ℝ, GameTheory.IsNashEquilibrium (fun i w ↦ -godmCost A α s i w) zEq) ∧
      IsInternalOpinionFeasible s ΔsStar μ ∧
      (∀ Δs : V → ℝ, IsInternalOpinionFeasible s Δs μ →
        overallOpinion A α (s + Δs) ≤ overallOpinion A α (s + ΔsStar)) ∧
      IsMinOn (fun w : EuclideanSpace ℝ V ↦
        boxLinearObj (contribIndex A α) s w + (l1RegObj lam w : EReal))
        Set.univ (WithLp.toLp 2 ΔsStar) ∧
      ∃ (xStar uStar : EuclideanSpace ℝ V),
        IsMinOn (fun w : EuclideanSpace ℝ V ↦
          boxLinearObj (contribIndex A α) s w + (l1RegObj lam w : EReal))
          Set.univ xStar ∧
        xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        Tendsto z atTop (𝓝 xStar) ∧
        Tendsto u atTop (𝓝 uStar) ∧
        -contribIndex A α ⬝ᵥ xStar.ofLp + l1RegObj lam xStar =
          -contribIndex A α ⬝ᵥ ΔsStar + l1RegObj lam (WithLp.toLp 2 ΔsStar) := by
  set ΔsStar := greedyOpinionMod A α s μ
  obtain ⟨hlam_nn, _, _, habove, hbelow⟩ :=
    (exists_threshold_greedyOpinionMod A α hs hμ).choose_spec
  set lam := (exists_threshold_greedyOpinionMod A α hs hμ).choose
  dsimp only
  have hfeas : IsInternalOpinionFeasible s ΔsStar μ :=
    greedyOpinionMod_feasible A α hs hμ
  have hbox_Δs : ΔsStar ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
    (isInternalOpinionFeasible_iff_mem_opinionBox.mp hfeas).1
  have hcap : ∀ i : V, |ΔsStar i| ≤
      1 - Real.sign (contribIndex A α i) * s i := by
    intro i
    by_cases hgi : contribIndex A α i = 0
    · have hΔ0 : ΔsStar i = 0 := greedyOpinionMod_apply_of_contribIndex_eq_zero s μ hgi
      simp [hΔ0, hgi]
    · rw [← signedOpinionCap_eq_one_sub_sign_mul s hgi, abs_greedyOpinionMod_apply A α hs hμ i]
      exact (Optimization.greedyFractionalKnapsack_feasible
        (fun _ _ ↦ zero_lt_one)
        (fun j _ ↦ signedOpinionCap_nonneg _ (hs j)) hμ).le_cap (Finset.mem_univ i)
  have habove' : ∀ i : V, lam < |contribIndex A α i| →
      ΔsStar i = Real.sign (contribIndex A α i) *
        (1 - Real.sign (contribIndex A α i) * s i) := by
    intro i hlt
    have hgi : contribIndex A α i ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlt
      linarith
    have hsat := habove i hlt
    have hsign_sq : Real.sign (contribIndex A α i) * Real.sign (contribIndex A α i) = 1 := by
      rcases lt_trichotomy (contribIndex A α i) 0 with hn | hz0 | hp
      · rw [Real.sign_of_neg hn]; norm_num
      · exact (hgi hz0).elim
      · rw [Real.sign_of_pos hp]; norm_num
    have hsub : ΔsStar i = Real.sign (contribIndex A α i) - s i := by
      change greedyOpinionMod A α s μ i = Real.sign (contribIndex A α i) - s i
      linarith [hsat.2]
    calc
      ΔsStar i = Real.sign (contribIndex A α i) - s i := hsub
      _ = Real.sign (contribIndex A α i) -
            (Real.sign (contribIndex A α i) * Real.sign (contribIndex A α i)) * s i := by
          rw [hsign_sq, one_mul]
      _ = Real.sign (contribIndex A α i) *
            (1 - Real.sign (contribIndex A α i) * s i) := by ring
  have hsign : ∀ i : V, Real.sign (contribIndex A α i) * ΔsStar i = |ΔsStar i| := by
    intro i
    by_cases hgi : contribIndex A α i = 0
    · have h0 : ΔsStar i = 0 := greedyOpinionMod_apply_of_contribIndex_eq_zero s μ hgi
      simp [hgi, h0]
    · change Real.sign (contribIndex A α i) * greedyOpinionMod A α s μ i =
        |greedyOpinionMod A α s μ i|
      rw [abs_greedyOpinionMod_apply A α hs hμ i, greedyOpinionMod_apply, ← mul_assoc]
      rcases lt_trichotomy (contribIndex A α i) 0 with hn | hz0 | hp
      · rw [Real.sign_of_neg hn]; ring
      · exact (hgi hz0).elim
      · rw [Real.sign_of_pos hp]; ring
  have hmin_Δs : IsMinOn (fun w : EuclideanSpace ℝ V ↦
      boxLinearObj (contribIndex A α) s w + (l1RegObj lam w : EReal))
      Set.univ (WithLp.toLp 2 ΔsStar) :=
    isMinOn_boxLinearObj_add_l1RegObj_of_threshold hs hlam_nn hcap habove' hbelow hsign
  obtain ⟨xStar, uStar, hmin_xStar, hbox_xStar, _, hx_tendsto, hz_tendsto, hu_tendsto⟩ :=
    tendsto_godmADMM (contribIndex A α) hs hlam_nn hρ hx hz hu
  have heq_obj : -contribIndex A α ⬝ᵥ xStar.ofLp + l1RegObj lam xStar =
      -contribIndex A α ⬝ᵥ ΔsStar + l1RegObj lam (WithLp.toLp 2 ΔsStar) := by
    have h1 := hmin_Δs (Set.mem_univ xStar)
    have h2 := hmin_xStar (Set.mem_univ (WithLp.toLp 2 ΔsStar))
    dsimp only [Set.mem_ofPred_eq] at h1 h2
    rw [boxLinearObj_of_mem (contribIndex A α) hbox_Δs,
      boxLinearObj_of_mem (contribIndex A α) hbox_xStar,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    exact le_antisymm h2 h1
  exact ⟨existsUnique_isNashEquilibrium_godmCost hloop hα s,
    hfeas,
    fun Δs hΔs ↦ overallOpinion_add_le_greedyOpinionMod hs hμ hΔs,
    hmin_Δs,
    xStar, uStar, hmin_xStar, hbox_xStar, hx_tendsto, hz_tendsto, hu_tendsto, heq_obj⟩

end EndToEndMainTheorem

/-! ### Constructive ADMM Trajectories and End-to-End Non-Vacuity Witness -/

section ConstructiveTrajectoriesAndNonVacuity

/-- Coupled ADMM iterate triple `(x^k, z^k, u^k)` generated recursively from initial state
`(x₀, z₀, u₀)` via `admmXStep`, `admmZStep`, and `admmUStep`. -/
noncomputable def godmADMMState {V : Type*} (g s : V → ℝ) (lam ρ : ℝ)
    (x₀ z₀ u₀ : EuclideanSpace ℝ V) :
    ℕ → EuclideanSpace ℝ V × EuclideanSpace ℝ V × EuclideanSpace ℝ V
  | 0 => (x₀, z₀, u₀)
  | k + 1 =>
    let st := godmADMMState g s lam ρ x₀ z₀ u₀ k
    let xNext := admmXStep g s ρ st.2.1 st.2.2
    let zNext := admmZStep lam ρ xNext st.2.2
    let uNext := admmUStep xNext zNext st.2.2
    (xNext, zNext, uNext)

/-- Base step of the coupled ADMM state recursion `godmADMMState`. -/
@[simp]
theorem godmADMMState_zero {V : Type*} (g s : V → ℝ) (lam ρ : ℝ)
    (x₀ z₀ u₀ : EuclideanSpace ℝ V) :
    godmADMMState g s lam ρ x₀ z₀ u₀ 0 = (x₀, z₀, u₀) :=
  (rfl)

/-- Successor step of the coupled ADMM state recursion `godmADMMState`. -/
@[simp]
theorem godmADMMState_succ {V : Type*} (g s : V → ℝ) (lam ρ : ℝ)
    (x₀ z₀ u₀ : EuclideanSpace ℝ V) (k : ℕ) :
    godmADMMState g s lam ρ x₀ z₀ u₀ (k + 1) =
      (admmXStep g s ρ (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.1
          (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2,
        admmZStep lam ρ
          (admmXStep g s ρ (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.1
            (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2)
          (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2,
        admmUStep
          (admmXStep g s ρ (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.1
            (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2)
          (admmZStep lam ρ
            (admmXStep g s ρ (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.1
              (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2)
            (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2)
          (godmADMMState g s lam ρ x₀ z₀ u₀ k).2.2) :=
  (rfl)

/-- For any problem parameters `(g, s, lam, ρ)` and initial triple `(x₀, z₀, u₀)`, there exist
sequences `(x, z, u)` starting at `(x₀, z₀, u₀)` and satisfying the exact GODM ADMM recurrences.
-/
theorem exists_godmADMM_traj {V : Type*} (g s : V → ℝ) (lam ρ : ℝ)
    (x₀ z₀ u₀ : EuclideanSpace ℝ V) :
    ∃ x z u : ℕ → EuclideanSpace ℝ V,
      x 0 = x₀ ∧ z 0 = z₀ ∧ u 0 = u₀ ∧
      (∀ k, x (k + 1) = admmXStep g s ρ (z k) (u k)) ∧
      (∀ k, z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k)) ∧
      (∀ k, u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)) := by
  let st := godmADMMState g s lam ρ x₀ z₀ u₀
  exact ⟨fun k ↦ (st k).1, fun k ↦ (st k).2.1, fun k ↦ (st k).2.2,
    rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- End-to-end joint-hypothesis non-vacuity witness on a nontrivial `Fin 3` loopless signed trust
network (`A 0 1 = 1 > 0`, `A 0 2 = -1 < 0`, `A 1 2 = -1`, `α = ![1 / 2, 1 / 8, 1 / 2]`, `s = 0`,
`μ = 3 / 2`, `ρ = 1`): all standing and local hypotheses of
`existsUnique_isNashEquilibrium_godmCost`, `overallOpinion_add_le_greedyOpinionMod`,
`tendsto_godmADMM`, `exact_admm_ergodic_rate_godm`, and
`godm_greedy_admm_equivalence_and_convergence` hold simultaneously, producing an exact ADMM
trajectory `(x, z, u)` converging strongly to a global minimizer and saddle point `(xStar, uStar)`
that matches the greedy optimal objective value and satisfies the `N = 1` ergodic consensus bound.
-/
theorem godm_admm_nonvacuity_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if (i = 0 ∨ i = 1) ∧ j = 2 then -1
      else 0
    let α : Fin 3 → ℝ := ![1 / 2, 1 / 8, 1 / 2]
    let s : Fin 3 → ℝ := 0
    let μ : ℝ := 3 / 2
    let ρ : ℝ := 1
    0 < A 0 1 ∧ A 0 2 < 0 ∧
      (trustDigraph A).IsLoopless ∧
      (∀ i : Fin 3, 0 < α i ∧ α i ≤ 1) ∧
      (∀ i : Fin 3, s i ∈ Set.Icc (-1 : ℝ) 1) ∧
      0 ≤ μ ∧ 0 < ρ ∧
      ∃ (hs : ∀ i : Fin 3, s i ∈ Set.Icc (-1 : ℝ) 1) (hμ : 0 ≤ μ),
        let lam := (exists_threshold_greedyOpinionMod A α hs hμ).choose
        0 ≤ lam ∧
        ∃ x z u : ℕ → EuclideanSpace ℝ (Fin 3),
          (∀ k, x (k + 1) = admmXStep (contribIndex A α) s ρ (z k) (u k)) ∧
          (∀ k, z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k)) ∧
          (∀ k, u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)) ∧
          (∃! zEq : Fin 3 → ℝ,
            GameTheory.IsNashEquilibrium (fun i w ↦ -godmCost A α s i w) zEq) ∧
          IsInternalOpinionFeasible s (greedyOpinionMod A α s μ) μ ∧
          (∀ Δs : Fin 3 → ℝ, IsInternalOpinionFeasible s Δs μ →
            overallOpinion A α (s + Δs) ≤
              overallOpinion A α (s + greedyOpinionMod A α s μ)) ∧
          ∃ xStar uStar : EuclideanSpace ℝ (Fin 3),
            IsMinOn (fun w : EuclideanSpace ℝ (Fin 3) ↦
              boxLinearObj (contribIndex A α) s w + (l1RegObj lam w : EReal))
              Set.univ xStar ∧
            xStar.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧
            ADMM.IsAdmmSaddlePoint (boxLinearObj (contribIndex A α) s)
              (fun w : EuclideanSpace ℝ (Fin 3) ↦ (l1RegObj lam w : EReal))
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
              0 xStar xStar (ρ • uStar) ∧
            Tendsto x atTop (𝓝 xStar) ∧
            Tendsto z atTop (𝓝 xStar) ∧
            Tendsto u atTop (𝓝 uStar) ∧
            -contribIndex A α ⬝ᵥ xStar.ofLp + l1RegObj lam xStar =
              -contribIndex A α ⬝ᵥ greedyOpinionMod A α s μ +
                l1RegObj lam (WithLp.toLp 2 (greedyOpinionMod A α s μ)) ∧
            ‖ADMM.ergodicAvg x 1 - ADMM.ergodicAvg z 1‖ ≤
              ((1 / (2 * ρ)) * (‖ρ • u 0 - ρ • uStar‖ + 1) ^ 2 +
                (ρ / 2) * ‖z 0 - xStar‖ ^ 2) / (1 : ℝ) := by
  intro A α s μ ρ
  obtain ⟨hloop, hα, _⟩ := neg_contribIndex_signed_network_witness
  have hA_pos : 0 < A 0 1 := by simp [A]
  have hA_neg : A 0 2 < 0 := by simp [A]
  have hs : ∀ i : Fin 3, s i ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦
    ⟨by norm_num [s], by norm_num [s]⟩
  have hμ : 0 ≤ μ := by norm_num [μ]
  have hρ : 0 < ρ := by norm_num [ρ]
  let lam := (exists_threshold_greedyOpinionMod A α hs hμ).choose
  have hlam : 0 ≤ lam := (exists_threshold_greedyOpinionMod A α hs hμ).choose_spec.1
  obtain ⟨x, z, u, _, _, _, hx, hz, hu⟩ :=
    exists_godmADMM_traj (contribIndex A α) s lam ρ 0 0 0
  obtain ⟨hNash, hfeas, hopt, _, xStar, uStar, hmin_xStar, hbox_xStar,
      hx_tendsto, hz_tendsto, hu_tendsto, heq_obj⟩ :=
    godm_greedy_admm_equivalence_and_convergence hloop hα hs hμ hρ hx hz hu
  obtain ⟨xStar', uStar', _, _, hsad', hx_tendsto', _, hu_tendsto'⟩ :=
    tendsto_godmADMM (contribIndex A α) hs hlam hρ hx hz hu
  have hx_eq : xStar' = xStar := tendsto_nhds_unique hx_tendsto' hx_tendsto
  have hu_eq : uStar' = uStar := tendsto_nhds_unique hu_tendsto' hu_tendsto
  rw [hx_eq, hu_eq] at hsad'
  obtain ⟨_, hcons, _⟩ :=
    exact_admm_ergodic_rate_godm (contribIndex A α) s hlam hρ hx hz hu hsad' Nat.one_pos
  rw [Nat.cast_one] at hcons
  exact ⟨hA_pos, hA_neg, hloop, hα, hs, hμ, hρ, hs, hμ, hlam,
    x, z, u, hx, hz, hu, hNash, hfeas, hopt,
    xStar, uStar, hmin_xStar, hbox_xStar, hsad',
    hx_tendsto, hz_tendsto, hu_tendsto, heq_obj, hcons⟩

end ConstructiveTrajectoriesAndNonVacuity

end Papers.arxiv_2103_05835
