module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Papers.arxiv_2104_14448.LogSeries
import TauCeti.Topology.ConnectedComponents

/-!
# Separation of the Locally Bounded and Continuous Plurisubharmonic Cores on Pseudoconvex Domains

This module formalizes the separation `pshCoreLocBounded Ω ⊂ pshCoreSmooth 0 Ω` on unbounded
pseudoconvex domains `Ω ⊆ EuclideanSpace ℂ (Fin n)` (`2 ≤ n`) from Tobias Harz,
"On smoothing of plurisubharmonic functions on unbounded domains" (`arXiv:2104.14448`).

For every `n ≥ 2`, we construct a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` and a nonempty open set `ω = {1 / 2 < ‖z‖ < 1} × B(0, 1) ⊆ Ω`
such that:

1. There exists a bounded (both above by `0` and below) locally bounded plurisubharmonic function
   `φ : EuclideanSpace ℂ (Fin n) → EReal` on `Ω` with `φ < 0` on `Ω` that is strictly
   plurisubharmonic on `ω`, witnessing `Disjoint ω (pshCoreLocBounded Ω)`.
2. Every continuous plurisubharmonic function `ψ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` with
   `ψ < 0` on `Ω` is constant on `ω`, witnessing `ω ⊆ pshCoreSmooth 0 Ω`.

Consequently, `pshCoreLocBounded Ω ⊂ pshCoreSmooth 0 Ω` and
`pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω`.

## Main declarations

* `Papers.arxiv_2104_14448.theorem_locboundedC0_bounded`: strengthened form producing `(Ω, ω)`
  together with a two-sided bounded locally bounded negative plurisubharmonic witness `φ`
  strictly plurisubharmonic on `ω`, `C⁰` constancy on `ω`, and the full core relations
  `Disjoint ω (pshCoreLocBounded Ω)`, `ω ⊆ pshCoreSmooth 0 Ω`,
  `pshCoreLocBounded Ω ⊂ pshCoreSmooth 0 Ω`, and `pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω`.
* `Papers.arxiv_2104_14448.theorem_locboundedC0`: separation of locally bounded and continuous
  plurisubharmonic cores on a pseudoconvex domain in `EuclideanSpace ℂ (Fin n)` for every
  `2 ≤ n`.

## Source correspondence

In `main.tex`:

* `` (Section 1, lines 236–243; proof in Section 2, lines 261–303;
  lower-bound observation in Section 4, line 433):
  `Papers.arxiv_2104_14448.theorem_locboundedC0_bounded`,
  `Papers.arxiv_2104_14448.theorem_locboundedC0`.

## Formalization Notes

In `main.tex` (Section 2, line 296), the proof defines
`φ := max(φ̃, -2)` without subtracting the upper bound `4`, which only yields `φ < 4` (rather than
`φ < 0` as required by Theorem 1(1)) when `|σ| < 1` on `closedBall 0 1`. Shifting by `-4` (or
shifting into `[-7, -1]` via `max φ̃ (-2) - 5` for strict negativity `φ < 0` on `Ω`) yields the
exact theorem statement as written while preserving two-sided boundedness.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

/-! ### Plurisubharmonicity of `log ‖w - w₀‖` on complex inner product spaces -/

section InnerProductLogNorm

private lemma isPlurisubharmonicOn_log_ofReal_norm_inner_sec2 {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] :
    IsPlurisubharmonicOn (fun w : W ↦ ENNReal.log (ENNReal.ofReal ‖w‖)) univ := by
  have hcont : ContinuousOn (fun w : W ↦ ENNReal.log (ENNReal.ofReal ‖w‖)) univ :=
    (ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp continuous_norm)).continuousOn
  refine ⟨fun _ _ ↦ ENNReal.log_lt_top_iff.2 ENNReal.ofReal_lt_top,
    hcont.upperSemicontinuousOn, fun w _ v hD M hM ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    let ℓ : W →L[ℂ] ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) • innerSL ℂ w
    have hℓ_psh : IsPlurisubharmonicOn (fun y : W ↦ ENNReal.log (ENNReal.ofReal ‖ℓ y‖)) univ :=
      isPlurisubharmonicOn_log_ofReal_norm isOpen_univ ℓ.differentiableOn
    have hℓ_le : ∀ y : W, ‖ℓ y‖ ≤ ‖y‖ := fun y ↦ by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, y⟫_ℂ‖ ≤ ‖y‖
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_le_iff₀ hw_pos]
      exact norm_inner_le_norm w y
    have hℓ_eq : ‖ℓ w‖ = ‖w‖ := by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, w⟫_ℂ‖ = ‖w‖
      rw [inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hw_pos.le)]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.norm_of_nonneg (sq_nonneg ‖w‖)]
      field_simp [hw_pos.ne']
    have hlog_le : ∀ y : W,
        ENNReal.log (ENNReal.ofReal ‖ℓ y‖) ≤ ENNReal.log (ENNReal.ofReal ‖y‖) := fun y ↦
      ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (hℓ_le y))
    have hdef := hℓ_psh.deficit_lintegral_le (mem_univ w) hD fun θ hθ ↦
      (hlog_le _).trans (hM θ hθ)
    rw [hℓ_eq] at hdef
    refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_)
      zero_le).trans hdef
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hlog_le _))

private lemma isPlurisubharmonicOn_log_ofReal_norm_sub_inner_sec2 {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (w₀ : W) :
    IsPlurisubharmonicOn (fun w : W ↦ ENNReal.log (ENNReal.ofReal ‖w - w₀‖)) univ := by
  have hpull := isPlurisubharmonicOn_log_ofReal_norm_inner_sec2.comp_continuousLinearMap_add_const
    (ContinuousLinearMap.id ℂ W) (-w₀)
  refine (hpull.mono fun _ _ ↦ trivial).congr fun w _ ↦ ?_
  simp [sub_eq_add_neg]

end InnerProductLogNorm

/-! ### Construction and geometric properties of the Section 2 domain `Ω` -/

section DomainConstruction

private lemma nontrivial_euclideanSpace_sec2 {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  refine ⟨⟨0, EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, fun h ↦ ?_⟩⟩
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) (⟨0, by omega⟩ : Fin n) =
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℂ)) (⟨0, by omega⟩ : Fin n) :=
    congrArg (fun p : EuclideanSpace ℂ (Fin n) ↦ p (⟨0, by omega⟩ : Fin n)) h
  simp at h0

private noncomputable def sec2Pot {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) (p : EuclideanSpace ℂ (Fin n)) : EReal :=
  logPotentialSeries a δ (fstCoordCLM hn p) +
    ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
    ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
    ((‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)

private noncomputable def sec2TildePhi {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) (p : EuclideanSpace ℂ (Fin n)) : EReal :=
  logPotentialSeries a δ (fstCoordCLM hn p) +
    ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
    ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
    ((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)

private noncomputable def sec2Sublevel {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) : Set (EuclideanSpace ℂ (Fin n)) :=
  {p | sec2Pot hn a δ w₀ p < (4 : EReal)}

private noncomputable def sec2Domain {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) : Set (EuclideanSpace ℂ (Fin n)) :=
  connectedComponentIn (sec2Sublevel hn a δ w₀) 0

private lemma isPlurisubharmonicOn_sec2Pot {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) :
    IsPlurisubharmonicOn (sec2Pot hn (circleApproxPt θ) δ w₀) univ := by
  have h1 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦
        logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p)) univ := by
    simpa only [preimage_univ] using hσ_psh.comp_continuousLinearMap (fstCoordCLM hn)
  have h2 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦ ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖))
      univ :=
    isPlurisubharmonicOn_log_ofReal_norm isOpen_univ (fstCoordCLM hn).differentiableOn
  have h3 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)) univ :=
    ((by
      simpa only [preimage_univ] using
        (isPlurisubharmonicOn_log_ofReal_norm_sub_inner_sec2 w₀).comp_continuousLinearMap
          (tailCoordsCLM hn) :
        IsPlurisubharmonicOn
          (fun p : EuclideanSpace ℂ (Fin n) ↦
            ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)) univ).const_mul
      (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have h4 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦
        ((‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)) univ :=
    ((isStrictlyPlurisubharmonicOn_norm_sq isOpen_univ univ_nonempty).isPlurisubharmonicOn).congr
      fun p _ ↦ by simp only [norm_sq_eq_fst_add_tail hn p]
  exact (((h1.add h2).add h3).add h4).congr fun _ _ ↦ rfl

private lemma sec2Pot_eq_sec2TildePhi_add {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) (p : EuclideanSpace ℂ (Fin n)) :
    sec2Pot hn a δ w₀ p =
      sec2TildePhi hn a δ w₀ p + (((1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal) := by
  dsimp only [sec2Pot, sec2TildePhi]
  set s := logPotentialSeries a δ (fstCoordCLM hn p) +
    ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
    ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)
  rw [add_assoc s, ← EReal.coe_add]
  congr 2
  ring

private lemma closedPolydisc_subset_sec2Sublevel {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 2) :
    prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) ⊆
      sec2Sublevel hn (circleApproxPt θ) δ w₀ := by
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
  change sec2Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (z, w)) < (4 : EReal)
  dsimp only [sec2Pot]
  rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE]
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have hsub_ge : 1 ≤ ‖w - w₀‖ := by
    have htri := norm_sub_norm_le w₀ w
    rw [norm_sub_rev, hw₀] at htri
    linarith
  have hsub_le : ‖w - w₀‖ ≤ 3 :=
    (norm_sub_le w w₀).trans (by linarith [hw₀])
  have hsub_pos : 0 < ‖w - w₀‖ := by linarith
  have hlog_w_le : Real.log ‖w - w₀‖ ≤ 2 := by
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact (Real.log_le_log hsub_pos hsub_le).trans hlog3
  have hlog_w_term :
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) ≤ (1 : EReal) := by
    rw [ENNReal.log_ofReal_of_pos hsub_pos, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hlog_z_le : ENNReal.log (ENNReal.ofReal ‖z‖) ≤ (0 : EReal) := by
    rw [← ENNReal.log_one, ENNReal.log_le_log_iff]
    exact ENNReal.ofReal_le_one.2 hz_norm
  have hsq_le : ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg w]
  have h12 : logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) <
      (1 : EReal) :=
    ((add_le_add le_rfl hlog_z_le).trans_eq (add_zero _)).trans_lt (hσ_abs z hz).2
  have h123 : logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) +
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) < (2 : EReal) := by
    have hlt1 : logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) +
        ((1 : ℝ) : EReal) < (2 : EReal) := by
      have h' := (EReal.add_lt_add_iff_coe_right 1).2 h12
      exact h'.trans_eq (by
        rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
          show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add]
        norm_num)
    exact (add_le_add le_rfl hlog_w_term).trans_lt hlt1
  have h1234 : logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) +
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
      ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) < (4 : EReal) := by
    have hlt2 : logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) +
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
        ((2 : ℝ) : EReal) < (4 : EReal) := by
      have h' := (EReal.add_lt_add_iff_coe_right 2).2 h123
      exact h'.trans_eq (by
        rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
          show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_add]
        norm_num)
    exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hsq_le)).trans_lt hlt2
  exact h1234

private lemma closedPolydisc_subset_sec2Domain {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 2) :
    prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) ⊆
      sec2Domain hn (circleApproxPt θ) δ w₀ := by
  have hsub := closedPolydisc_subset_sec2Sublevel hn θ hσ_abs hw₀
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) :=
    ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩, map_zero _⟩
  have hpre : IsPreconnected (prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1)) :=
    ((convex_closedBall (0 : ℂ) 1).prod (convex_closedBall 0 1)).isPreconnected.image _
      (prodToEuclideanCLE hn).continuous.continuousOn
  exact hpre.subset_connectedComponentIn h0_mem hsub

private lemma lines_subset_sec2Domain {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δ j)
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 2) :
    (∀ z : ℂ, prodToEuclideanCLE hn (z, w₀) ∈ sec2Domain hn (circleApproxPt θ) δ w₀) ∧
      (∀ w : EuclideanSpace ℂ (Fin (n - 1)),
        prodToEuclideanCLE hn (0, w) ∈ sec2Domain hn (circleApproxPt θ) δ w₀) ∧
      (∀ (j : ℕ) (w : EuclideanSpace ℂ (Fin (n - 1))),
        prodToEuclideanCLE hn (circleApproxPt θ j, w) ∈
          sec2Domain hn (circleApproxPt θ) δ w₀) := by
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω₀ := sec2Sublevel hn (circleApproxPt θ) δ w₀
  let Ω := sec2Domain hn (circleApproxPt θ) δ w₀
  have hΩ₀_open : IsOpen Ω₀ :=
    (isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec2Pot hn θ hσ_psh w₀) 4).isOpen
  have hpoly_Ω : prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) ⊆ Ω :=
    closedPolydisc_subset_sec2Domain hn θ hσ_abs hw₀
  have hsub_Ω : ∀ {S : Set (EuclideanSpace ℂ (Fin n))},
      IsPreconnected S → S ⊆ Ω₀ → (∃ q ∈ S, q ∈ Ω) → S ⊆ Ω := by
    rintro S hS hSΩ₀ ⟨q, hqS, hqΩ⟩
    have heq : connectedComponentIn (sec2Sublevel hn (circleApproxPt θ) δ w₀) q =
        sec2Domain hn (circleApproxPt θ) δ w₀ :=
      (connectedComponentIn_eq hqΩ).symm
    change S ⊆ sec2Domain hn (circleApproxPt θ) δ w₀
    rw [← heq]
    exact hS.subset_connectedComponentIn hqS hSΩ₀
  have hV_sub_Ω₀ : ∀ j : ℕ, (fun w : W ↦ prodToEuclideanCLE hn (circleApproxPt θ j, w)) '' univ ⊆
      Ω₀ := by
    rintro j _ ⟨w, _, rfl⟩
    change sec2Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (circleApproxPt θ j, w)) < 4
    dsimp only [sec2Pot]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE,
      logPotentialSeries_eq_bot_of_eq (hδ_pos j) rfl, EReal.bot_add, EReal.bot_add, EReal.bot_add]
    exact EReal.bot_lt_coe 4
  have hV0_sub_Ω₀ : (fun w : W ↦ prodToEuclideanCLE hn (0, w)) '' univ ⊆ Ω₀ := by
    rintro _ ⟨w, _, rfl⟩
    change sec2Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (0, w)) < 4
    dsimp only [sec2Pot]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE, norm_zero,
      ENNReal.ofReal_zero, ENNReal.log_zero, EReal.add_bot, EReal.bot_add, EReal.bot_add]
    exact EReal.bot_lt_coe 4
  have hH_sub_Ω₀ : (fun z : ℂ ↦ prodToEuclideanCLE hn (z, w₀)) '' univ ⊆ Ω₀ := by
    rintro _ ⟨z, _, rfl⟩
    change sec2Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (z, w₀)) < 4
    dsimp only [sec2Pot]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE, sub_self, norm_zero,
      ENNReal.ofReal_zero, ENNReal.log_zero]
    have hmul_bot : ((1 / 2 : ℝ) : EReal) * ⊥ = ⊥ :=
      EReal.coe_mul_bot_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hmul_bot, EReal.add_bot, EReal.bot_add]
    exact EReal.bot_lt_coe 4
  have h00_Ω : prodToEuclideanCLE hn (0, 0) ∈ Ω :=
    hpoly_Ω ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hV0_Ω : (fun w : W ↦ prodToEuclideanCLE hn (0, w)) '' univ ⊆ Ω :=
    hsub_Ω (isPreconnected_univ.image _ (by fun_prop)) hV0_sub_Ω₀
      ⟨_, mem_image_of_mem _ (mem_univ 0), h00_Ω⟩
  have h0w₀_Ω : prodToEuclideanCLE hn (0, w₀) ∈ Ω :=
    hV0_Ω (mem_image_of_mem _ (mem_univ w₀))
  have hH_Ω : (fun z : ℂ ↦ prodToEuclideanCLE hn (z, w₀)) '' univ ⊆ Ω :=
    hsub_Ω (isPreconnected_univ.image _ (by fun_prop)) hH_sub_Ω₀
      ⟨_, mem_image_of_mem _ (mem_univ 0), h0w₀_Ω⟩
  refine ⟨fun z ↦ hH_Ω (mem_image_of_mem _ (mem_univ z)),
    fun w ↦ hV0_Ω (mem_image_of_mem _ (mem_univ w)), fun j w ↦ ?_⟩
  have hVj_Ω : (fun y : W ↦ prodToEuclideanCLE hn (circleApproxPt θ j, y)) '' univ ⊆ Ω :=
    hsub_Ω (isPreconnected_univ.image _ (by fun_prop)) (hV_sub_Ω₀ j)
      ⟨_, mem_image_of_mem _ (mem_univ w₀), hH_Ω (mem_image_of_mem _ (mem_univ _))⟩
  exact hVj_Ω (mem_image_of_mem _ (mem_univ w))

end DomainConstruction

/-! ### Bounded locally bounded witness strictly PSH on `ω` and `C⁰` constancy -/

section WitnessAndRigidity

private noncomputable def sec2OpenSet {n : ℕ} (hn : 2 ≤ n) : Set (EuclideanSpace ℂ (Fin n)) :=
  prodToEuclideanCLE hn ''
    ({z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} ×ˢ ball (0 : EuclideanSpace ℂ (Fin (n - 1))) 1)

private lemma isOpen_sec2OpenSet {n : ℕ} (hn : 2 ≤ n) : IsOpen (sec2OpenSet hn) :=
  (prodToEuclideanCLE hn).toHomeomorph.isOpenMap _
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).prod isOpen_ball)

private lemma nonempty_sec2OpenSet {n : ℕ} (hn : 2 ≤ n) : (sec2OpenSet hn).Nonempty :=
  ⟨prodToEuclideanCLE hn ((3 / 4 : ℂ), 0),
    ⟨((3 / 4 : ℂ), 0), ⟨⟨by norm_num, by norm_num⟩, mem_ball_self zero_lt_one⟩, rfl⟩⟩

private lemma sec2OpenSet_subset_domain {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 2) :
    sec2OpenSet hn ⊆ sec2Domain hn (circleApproxPt θ) δ w₀ :=
  (image_mono (Set.prod_mono
    (show {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} ⊆ closedBall (0 : ℂ) 1 from
      fun _ hz ↦ mem_closedBall_zero_iff.2 hz.2.le)
    ball_subset_closedBall)).trans
    (closedPolydisc_subset_sec2Domain hn θ hσ_abs hw₀)

private lemma exists_bounded_locBounded_psh_strictlyPsh {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ)
    {δ : ℕ → ℝ} (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 2) :
    ∃ φ : EuclideanSpace ℂ (Fin n) → EReal,
      IsPlurisubharmonicOn φ (sec2Domain hn (circleApproxPt θ) δ w₀) ∧
      IsLocallyBoundedOn φ (sec2Domain hn (circleApproxPt θ) δ w₀) ∧
      (∀ p ∈ sec2Domain hn (circleApproxPt θ) δ w₀, φ p < (0 : EReal)) ∧
      (∃ m : ℝ, ∀ p ∈ sec2Domain hn (circleApproxPt θ) δ w₀, (m : EReal) ≤ φ p) ∧
      IsStrictlyPlurisubharmonicOn φ (sec2OpenSet hn) := by
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω₀ := sec2Sublevel hn (circleApproxPt θ) δ w₀
  let Ω := sec2Domain hn (circleApproxPt θ) δ w₀
  let ω₀ := sec2OpenSet hn
  have hΩ_pconv : IsPseudoconvex Ω :=
    (isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec2Pot hn θ hσ_psh w₀) 4).connectedComponentIn 0
  have hΩ_open : IsOpen Ω := hΩ_pconv.isOpen
  have hΩ_sub_Ω₀ : Ω ⊆ Ω₀ := connectedComponentIn_subset Ω₀ 0
  have hω_open : IsOpen ω₀ := isOpen_sec2OpenSet hn
  have hω_ne : ω₀.Nonempty := nonempty_sec2OpenSet hn
  have hω_sub : ω₀ ⊆ Ω := sec2OpenSet_subset_domain hn θ hσ_abs hw₀
  have htilde_psh : IsPlurisubharmonicOn (sec2TildePhi hn (circleApproxPt θ) δ w₀) univ := by
    have h1 : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p)) univ := by
      simpa only [preimage_univ] using hσ_psh.comp_continuousLinearMap (fstCoordCLM hn)
    have h2 : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦ ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖))
        univ :=
      isPlurisubharmonicOn_log_ofReal_norm isOpen_univ (fstCoordCLM hn).differentiableOn
    have h3 : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖))
        univ :=
      ((by
        simpa only [preimage_univ] using
          (isPlurisubharmonicOn_log_ofReal_norm_sub_inner_sec2 w₀).comp_continuousLinearMap
            (tailCoordsCLM hn) :
          IsPlurisubharmonicOn
            (fun p : EuclideanSpace ℂ (Fin n) ↦
              ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)) univ).const_mul
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have h4a : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦ ((‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal)) univ :=
      (isPlurisubharmonicOn_norm_rpow isOpen_univ (fstCoordCLM hn).differentiableOn
        two_pos).congr fun p _ ↦ by simp
    have h4b : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          (((1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)) univ :=
      have hsq : IsPlurisubharmonicOn
          (fun p : EuclideanSpace ℂ (Fin n) ↦ ((‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)) univ := by
        simpa only [preimage_univ] using
          ((isStrictlyPlurisubharmonicOn_norm_sq isOpen_univ univ_nonempty).isPlurisubharmonicOn
            : IsPlurisubharmonicOn
              (fun w : EuclideanSpace ℂ (Fin (n - 1)) ↦ ((‖w‖ ^ 2 : ℝ) : EReal)) univ
            ).comp_continuousLinearMap (tailCoordsCLM hn)
      (hsq.const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun p _ ↦ by simp
    have h4 : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          ((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal))
        univ :=
      (h4a.add h4b).congr fun _ _ ↦ (EReal.coe_add _ _).symm
    exact (((h1.add h2).add h3).add h4).congr fun _ _ ↦ rfl
  have htilde_lt_on_Ω : ∀ p ∈ Ω,
      sec2TildePhi hn (circleApproxPt θ) δ w₀ p <
        (4 : EReal) - (((1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal) := fun p hp ↦ by
    have hp₀ : sec2Pot hn (circleApproxPt θ) δ w₀ p < (4 : EReal) := hΩ_sub_Ω₀ hp
    rw [sec2Pot_eq_sec2TildePhi_add] at hp₀
    have heq := EReal.add_lt_add_iff_coe_right (-((1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2))
      (x := sec2TildePhi hn (circleApproxPt θ) δ w₀ p +
        (((1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)) (y := (4 : EReal))
    have hlt := heq.2 hp₀
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      EReal.coe_neg, ← sub_eq_add_neg] at hlt
  have htilde_lt_four_on_Ω : ∀ p ∈ Ω,
      sec2TildePhi hn (circleApproxPt θ) δ w₀ p < (4 : EReal) := fun p hp ↦ by
    refine (htilde_lt_on_Ω p hp).trans_le ?_
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact add_le_of_nonpos_right (EReal.coe_nonpos.2 (by
      exact neg_nonpos.2 (mul_nonneg (by norm_num) (sq_nonneg _))))
  have htilde_gt_on_ω : ∀ p ∈ ω₀,
      ((-2 : ℝ) : EReal) < sec2TildePhi hn (circleApproxPt θ) δ w₀ p := by
    rintro _ ⟨⟨z, w⟩, ⟨⟨hz_low, hz_high⟩, hw⟩, rfl⟩
    dsimp only [sec2TildePhi]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE]
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz_high.le
    have hz_pos : 0 < ‖z‖ := by linarith
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hsub_ge : 1 < ‖w - w₀‖ := by
      have htri := norm_sub_norm_le w₀ w
      rw [norm_sub_rev, hw₀] at htri
      linarith
    have hlog_w_pos : (0 : EReal) ≤
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) := by
      rw [ENNReal.log_ofReal_of_pos (zero_lt_one.trans hsub_ge), ← EReal.coe_mul]
      exact EReal.coe_nonneg.2 (mul_nonneg (by norm_num) (Real.log_nonneg hsub_ge.le))
    have hlog_z_gt : ((-1 : ℝ) : EReal) < ENNReal.log (ENNReal.ofReal ‖z‖) := by
      have hlog_half : Real.log (1 / 2 : ℝ) > -1 := by
        rw [one_div, Real.log_inv]
        have hlt1 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          linarith
        linarith
      have hlt_z : Real.log (1 / 2 : ℝ) < Real.log ‖z‖ := Real.log_lt_log (by norm_num) hz_low
      rw [ENNReal.log_ofReal_of_pos hz_pos, EReal.coe_lt_coe_iff]
      linarith
    have hsq_pos : (0 : EReal) < ((‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_pos.2 (by positivity)
    have h12 : ((-2 : ℝ) : EReal) <
        logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) := by
      have hsum := EReal.add_lt_add (hσ_abs z hz_cb).1 hlog_z_gt
      rwa [← EReal.coe_add, show (-1 : ℝ) + -1 = -2 by norm_num] at hsum
    have h123 : ((-2 : ℝ) : EReal) <
        logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) +
          ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) :=
      h12.trans_le (le_add_of_nonneg_right hlog_w_pos)
    have hlt_add :
        ((-2 : ℝ) : EReal) + ((‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) <
          logPotentialSeries (circleApproxPt θ) δ z + ENNReal.log (ENNReal.ofReal ‖z‖) +
            ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
            ((‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) :=
      (EReal.add_lt_add_iff_coe_right (‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2)).2 h123
    have hpos_sum : ((-2 : ℝ) : EReal) <
        ((-2 : ℝ) : EReal) + ((‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [EReal.coe_pos.1 hsq_pos]
    exact hpos_sum.trans hlt_add
  have hbase_psh : IsPlurisubharmonicOn
      (fun p ↦ max (sec2TildePhi hn (circleApproxPt θ) δ w₀ p) ((-2 : ℝ) : EReal)) univ :=
    htilde_psh.max (isPlurisubharmonicOn_coe_const (-2) univ)
  let φ : EuclideanSpace ℂ (Fin n) → EReal :=
    fun p ↦ max (sec2TildePhi hn (circleApproxPt θ) δ w₀ p) ((-2 : ℝ) : EReal) + ((-5 : ℝ) : EReal)
  have hφ_psh : IsPlurisubharmonicOn φ Ω :=
    (hbase_psh.add (isPlurisubharmonicOn_coe_const (-5) univ)).mono (subset_univ _)
  have hφ_bounds : ∀ p ∈ Ω, ((-7 : ℝ) : EReal) ≤ φ p ∧ φ p ≤ ((-1 : ℝ) : EReal) := fun p hp ↦ by
    refine ⟨?_, ?_⟩
    · have hle : ((-2 : ℝ) : EReal) + ((-5 : ℝ) : EReal) ≤ φ p :=
        add_le_add (le_max_right _ _) le_rfl
      rwa [← EReal.coe_add, show (-2 : ℝ) + -5 = -7 by norm_num] at hle
    · have hlt : max (sec2TildePhi hn (circleApproxPt θ) δ w₀ p) ((-2 : ℝ) : EReal) ≤ (4 : EReal) :=
        max_le (htilde_lt_four_on_Ω p hp).le (EReal.coe_le_coe_iff.2 (by norm_num))
      have hsum : φ p ≤ (4 : EReal) + ((-5 : ℝ) : EReal) := add_le_add hlt le_rfl
      have h45 : (4 : EReal) + ((-5 : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by
        rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_add]
        norm_num
      exact hsum.trans_eq h45
  have hφ_lb : IsLocallyBoundedOn φ Ω :=
    IsLocallyBoundedOn.of_bounds hΩ_open (fun p hp ↦ (hφ_bounds p hp).1)
      fun p hp ↦ (hφ_bounds p hp).2
  have hφ_neg : ∀ p ∈ Ω, φ p < (0 : EReal) := fun p hp ↦
    (hφ_bounds p hp).2.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
  have hφ_eq_on_ω : EqOn
      (fun p ↦ sec2TildePhi hn (circleApproxPt θ) δ w₀ p + ((-5 : ℝ) : EReal)) φ ω₀ :=
    fun p hp ↦ by
      dsimp only [φ]
      rw [max_eq_left (htilde_gt_on_ω p hp).le]
  have hφ_strict_ω : IsStrictlyPlurisubharmonicOn φ ω₀ := by
    have hw_ne_sub : ∀ p ∈ ω₀,
        logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
          ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
          ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) ≠
          ⊥ := by
      rintro _ ⟨⟨z, w⟩, ⟨⟨hz_low, hz_high⟩, hw⟩, rfl⟩
      rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE]
      have hz_pos : 0 < ‖z‖ := by linarith
      have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      have hsub_pos : 0 < ‖w - w₀‖ := by
        have htri := norm_sub_norm_le w₀ w
        rw [norm_sub_rev, hw₀] at htri
        linarith
      have h1 : logPotentialSeries (circleApproxPt θ) δ z ≠ ⊥ :=
        ((EReal.bot_lt_coe (-1)).trans (hσ_abs z (mem_closedBall_zero_iff.2 hz_high.le)).1).ne'
      have h2 : ENNReal.log (ENNReal.ofReal ‖z‖) ≠ ⊥ := by
        rw [ENNReal.log_ofReal_of_pos hz_pos]
        exact EReal.coe_ne_bot _
      have h3 : ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) ≠ ⊥ := by
        rw [ENNReal.log_ofReal_of_pos hsub_pos, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨h1, h2⟩, h3⟩
    have hrest_psh : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
            ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
            ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)) ω₀ := by
      have h1 : IsPlurisubharmonicOn
          (fun p : EuclideanSpace ℂ (Fin n) ↦
            logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p)) univ := by
        simpa only [preimage_univ] using hσ_psh.comp_continuousLinearMap (fstCoordCLM hn)
      have h2 : IsPlurisubharmonicOn
          (fun p : EuclideanSpace ℂ (Fin n) ↦ ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖))
          univ :=
        isPlurisubharmonicOn_log_ofReal_norm isOpen_univ (fstCoordCLM hn).differentiableOn
      have h3 : IsPlurisubharmonicOn
          (fun p : EuclideanSpace ℂ (Fin n) ↦
            ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖))
          univ :=
        ((by
          simpa only [preimage_univ] using
            (isPlurisubharmonicOn_log_ofReal_norm_sub_inner_sec2 w₀).comp_continuousLinearMap
              (tailCoordsCLM hn) :
          IsPlurisubharmonicOn
            (fun p : EuclideanSpace ℂ (Fin n) ↦
              ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)) univ).const_mul
          (by norm_num : (0 : ℝ) ≤ 1 / 2))
      exact ((h1.add h2).add h3).mono (subset_univ _)
    have hhalf_sq_strict : IsStrictlyPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          (((1 / 2 : ℝ) * ‖p‖ ^ 2 - 5 : ℝ) : EReal)) ω₀ :=
      (((isStrictlyPlurisubharmonicOn_norm_sq hω_open hω_ne).const_mul
        (by norm_num : (0 : ℝ) < 1 / 2)).add_const (-5)).congr fun p _ ↦ by
        dsimp only [Pi.add_apply]
        rw [← EReal.coe_mul, ← EReal.coe_add, ← sub_eq_add_neg]
    have hrem_psh : IsPlurisubharmonicOn
        (fun p : EuclideanSpace ℂ (Fin n) ↦
          logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
            ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
            ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
            (((1 / 2 : ℝ) * ‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal)) ω₀ :=
      hrest_psh.add
        (((isPlurisubharmonicOn_norm_rpow isOpen_univ (fstCoordCLM hn).differentiableOn
          two_pos).const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)).mono (subset_univ _) |>.congr
          fun p _ ↦ by simp)
    have hrem_ne_bot : ∃ p ∈ ω₀,
        logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
          ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
          ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
          (((1 / 2 : ℝ) * ‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := by
      obtain ⟨p, hp⟩ := hω_ne
      exact ⟨p, hp, EReal.add_ne_bot_iff.2 ⟨hw_ne_sub p hp, EReal.coe_ne_bot _⟩⟩
    have hsum_strict := hhalf_sq_strict.add_coe_right hrem_psh hrem_ne_bot
    refine hsum_strict.congr (fun p hp ↦ ?_)
    have heq_left : sec2TildePhi hn (circleApproxPt θ) δ w₀ p + ((-5 : ℝ) : EReal) =
        (logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
            ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
            ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
            (((1 / 2 : ℝ) * ‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal)) +
          (((1 / 2 : ℝ) * ‖p‖ ^ 2 - 5 : ℝ) : EReal) := by
      dsimp only [sec2TildePhi]
      rw [norm_sq_eq_fst_add_tail hn p]
      set s := logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
        ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)
      have hquad :
          ((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal) +
            ((-5 : ℝ) : EReal) =
          (((1 / 2 : ℝ) * ‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal) +
            (((1 / 2 : ℝ) * (‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2) - 5 : ℝ) :
              EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add]
        congr 1
        ring
      calc
        s + ((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal) +
            ((-5 : ℝ) : EReal)
          = s + (((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal) +
              ((-5 : ℝ) : EReal)) := by rw [add_assoc]
        _ = s + ((((1 / 2 : ℝ) * ‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal) +
              (((1 / 2 : ℝ) * (‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2) - 5 : ℝ) :
                EReal)) := by
              rw [hquad]
        _ = (s + (((1 / 2 : ℝ) * ‖fstCoordCLM hn p‖ ^ 2 : ℝ) : EReal)) +
              (((1 / 2 : ℝ) * (‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2) - 5 : ℝ) :
                EReal) := by
              rw [← add_assoc s]
    exact heq_left.symm.trans (hφ_eq_on_ω hp)
  exact ⟨φ, hφ_psh, hφ_lb, hφ_neg, ⟨-7, fun p hp ↦ (hφ_bounds p hp).1⟩, hφ_strict_ω⟩

private lemma const_on_annulus_of_continuous_psh_neg {n : ℕ} (hn : 2 ≤ n) {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ))
    {δ : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ j)
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 2)
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hψ_psh : IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal))
      (sec2Domain hn (circleApproxPt θ) δ w₀))
    (hψ_cont : ContinuousOn ψ (sec2Domain hn (circleApproxPt θ) δ w₀))
    (hψ_neg : ∀ p ∈ sec2Domain hn (circleApproxPt θ) δ w₀, ψ p < 0) :
    ∃ c : ℝ, ∀ p ∈ sec2OpenSet hn, ψ p = c := by
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω := sec2Domain hn (circleApproxPt θ) δ w₀
  have hpoly_Ω : prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) ⊆ Ω :=
    closedPolydisc_subset_sec2Domain hn θ hσ_abs hw₀
  obtain ⟨hH_mem, hV0_mem, hV_mem⟩ := lines_subset_sec2Domain hn θ hδ_pos hσ_psh hσ_abs hw₀
  let L_fst : ℂ →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (prodToEuclideanCLE hn : ℂ × W →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
      (ContinuousLinearMap.inl ℂ ℂ W)
  let L_snd : W →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (prodToEuclideanCLE hn : ℂ × W →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
      (ContinuousLinearMap.inr ℂ ℂ W)
  have hL_fst_add : ∀ (z : ℂ) (w : W),
      L_fst z + prodToEuclideanCLE hn (0, w) = prodToEuclideanCLE hn (z, w) := fun z w ↦ by
    dsimp only [L_fst]
    change prodToEuclideanCLE hn (z, 0) + prodToEuclideanCLE hn (0, w) = _
    rw [← map_add]; simp
  have hL_snd_add : ∀ (z : ℂ) (w : W),
      L_snd w + prodToEuclideanCLE hn (z, 0) = prodToEuclideanCLE hn (z, w) := fun z w ↦ by
    dsimp only [L_snd]
    change prodToEuclideanCLE hn (0, w) + prodToEuclideanCLE hn (z, 0) = _
    rw [← map_add]; simp
  let c₀ : ℝ := ψ (prodToEuclideanCLE hn (0, w₀))
  have hH_const : ∀ z : ℂ, ψ (prodToEuclideanCLE hn (z, w₀)) = c₀ := fun z ↦ by
    have hpsh_H : IsPlurisubharmonicOn
        (fun ζ : ℂ ↦ (ψ (L_fst ζ + prodToEuclideanCLE hn (0, w₀)) : EReal)) univ := by
      have hp := hψ_psh.comp_continuousLinearMap_add_const L_fst (prodToEuclideanCLE hn (0, w₀))
      have huniv : {w : ℂ | L_fst w + prodToEuclideanCLE hn (0, w₀) ∈ Ω} = univ := by
        ext ζ
        change L_fst ζ + prodToEuclideanCLE hn (0, w₀) ∈ Ω ↔ ζ ∈ univ
        rw [hL_fst_add]
        exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hH_mem ζ⟩
      change IsPlurisubharmonicOn _ {w : ℂ | L_fst w + prodToEuclideanCLE hn (0, w₀) ∈ Ω} at hp
      rwa [huniv] at hp
    have heq := hpsh_H.eq_const_of_bddAbove_complex (M := 0)
      (fun ζ ↦ EReal.coe_le_coe_iff.2 (by rw [hL_fst_add]; exact (hψ_neg _ (hH_mem ζ)).le)) z 0
    rw [hL_fst_add, hL_fst_add] at heq
    exact EReal.coe_eq_coe_iff.1 heq
  have hV0_const : ∀ w : W, ψ (prodToEuclideanCLE hn (0, w)) = c₀ := fun w ↦ by
    have hpsh_V0 : IsPlurisubharmonicOn
        (fun y : W ↦ (ψ (L_snd y + prodToEuclideanCLE hn (0, 0)) : EReal)) univ := by
      have hp := hψ_psh.comp_continuousLinearMap_add_const L_snd (prodToEuclideanCLE hn (0, 0))
      have huniv : {y : W | L_snd y + prodToEuclideanCLE hn (0, 0) ∈ Ω} = univ := by
        ext y
        change L_snd y + prodToEuclideanCLE hn (0, 0) ∈ Ω ↔ y ∈ univ
        rw [hL_snd_add]
        exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hV0_mem y⟩
      change IsPlurisubharmonicOn _ {y : W | L_snd y + prodToEuclideanCLE hn (0, 0) ∈ Ω} at hp
      rwa [huniv] at hp
    have heq := hpsh_V0.eq_const_of_bddAbove_univ (M := 0)
      (fun y ↦ EReal.coe_le_coe_iff.2 (by rw [hL_snd_add]; exact (hψ_neg _ (hV0_mem y)).le))
      w w₀
    rw [hL_snd_add, hL_snd_add] at heq
    exact (EReal.coe_eq_coe_iff.1 heq).trans (hH_const 0)
  have hV_const : ∀ (j : ℕ) (w : W), ψ (prodToEuclideanCLE hn (circleApproxPt θ j, w)) = c₀ :=
    fun j w ↦ by
      let z_j : ℂ := circleApproxPt θ j
      have hpsh_V : IsPlurisubharmonicOn
          (fun y : W ↦ (ψ (L_snd y + prodToEuclideanCLE hn (z_j, 0)) : EReal)) univ := by
        have hp := hψ_psh.comp_continuousLinearMap_add_const L_snd (prodToEuclideanCLE hn (z_j, 0))
        have huniv : {y : W | L_snd y + prodToEuclideanCLE hn (z_j, 0) ∈ Ω} = univ := by
          ext y
          change L_snd y + prodToEuclideanCLE hn (z_j, 0) ∈ Ω ↔ y ∈ univ
          rw [hL_snd_add]
          exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hV_mem j y⟩
        change IsPlurisubharmonicOn _ {y : W | L_snd y + prodToEuclideanCLE hn (z_j, 0) ∈ Ω} at hp
        rwa [huniv] at hp
      have heq := hpsh_V.eq_const_of_bddAbove_univ (M := 0)
        (fun y ↦ EReal.coe_le_coe_iff.2 (by rw [hL_snd_add]; exact (hψ_neg _ (hV_mem j y)).le))
        w w₀
      rw [hL_snd_add, hL_snd_add] at heq
      exact (EReal.coe_eq_coe_iff.1 heq).trans (hH_const z_j)
  refine ⟨c₀, ?_⟩
  rintro _ ⟨⟨z, w⟩, ⟨⟨_, hz_lt⟩, hw⟩, rfl⟩
  let ι_w : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ L_fst ζ + prodToEuclideanCLE hn (0, w)
  have hι_eq : ∀ ζ : ℂ, ι_w ζ = prodToEuclideanCLE hn (ζ, w) := fun ζ ↦ hL_fst_add ζ w
  have hι_cont : Continuous ι_w := (L_fst.continuous.add continuous_const)
  have hcb_sub : ι_w '' closedBall (0 : ℂ) 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [hι_eq]
    exact hpoly_Ω ⟨(ζ, w), ⟨hζ, ball_subset_closedBall hw⟩, rfl⟩
  let f : ℂ → ℝ := fun ζ ↦ ψ (ι_w ζ)
  have hf_cont : ContinuousOn f (closedBall 0 1) :=
    hψ_cont.comp hι_cont.continuousOn fun ζ hζ ↦ hcb_sub (mem_image_of_mem _ hζ)
  have hf_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (f ζ : EReal)) (ball 0 1) := by
    have hp := hψ_psh.comp_continuousLinearMap_add_const L_fst (prodToEuclideanCLE hn (0, w))
    refine hp.mono fun ζ hζ ↦ ?_
    change ι_w ζ ∈ Ω
    exact hcb_sub (mem_image_of_mem _ (ball_subset_closedBall hζ))
  have hf_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, f ζ = c₀ := fun ζ hζ ↦ by
    let S : Set ℂ := Set.range (circleApproxPt θ)
    have hmem_cl : ζ ∈ closure S := sphere_subset_closure_range_circleApproxPt hθ_dense hζ
    have : (𝓝[S] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
    have hcont_at : ContinuousAt (fun ξ : ℂ ↦ ψ (ι_w ξ)) ζ := by
      have h_Ω : ι_w ζ ∈ Ω := hcb_sub (mem_image_of_mem _ (sphere_subset_closedBall hζ))
      have hΩ_open : IsOpen Ω :=
        ((isPseudoconvex_sublevel_of_isPlurisubharmonicOn
          (isPlurisubharmonicOn_sec2Pot hn θ hσ_psh w₀) 4).connectedComponentIn 0).isOpen
      exact (hψ_cont.continuousAt (hΩ_open.mem_nhds h_Ω)).comp hι_cont.continuousAt
    have ht1 : Tendsto f (𝓝[S] ζ) (𝓝 (f ζ)) := hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto f (𝓝[S] ζ) (𝓝 c₀) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ξ ⟨j, hj⟩ ↦ by
        dsimp only [f]
        rw [← hj, hι_eq, hV_const j w])
    exact tendsto_nhds_unique ht1 ht2
  have hf_le_c₀ : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≤ c₀ := fun ζ hζ ↦ by
    have husc : UpperSemicontinuousOn (fun ξ : ℂ ↦ (f ξ : EReal)) (closedBall 0 1) :=
      ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hf_cont).upperSemicontinuousOn
    obtain ⟨ζ_fr, hζ_fr, hmax⟩ :=
      (hf_psh.mono (interior_closedBall (0 : ℂ) one_ne_zero).le).exists_mem_frontier_forall_le
        (isCompact_closedBall (0 : ℂ) 1) (nonempty_closedBall.2 zero_le_one) husc
    have hle := EReal.coe_le_coe_iff.1 (hmax ζ hζ)
    rwa [hf_sph ζ_fr (frontier_closedBall_subset_sphere hζ_fr)] at hle
  have hf_0 : f 0 = c₀ := by
    dsimp only [f]
    rw [hι_eq, hV0_const w]
  have hf_ball : ∀ ζ ∈ ball (0 : ℂ) 1, (f ζ : EReal) = (c₀ : EReal) := fun ζ hζ ↦ by
    have hconn : IsConnected (ball (0 : ℂ) 1) :=
      ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
    have heq := hf_psh.eq_of_le_of_isConnected isOpen_ball hconn (mem_ball_self zero_lt_one)
      (fun ξ hξ ↦ by
        rw [hf_0]
        exact EReal.coe_le_coe_iff.2 (hf_le_c₀ ξ (ball_subset_closedBall hξ)))
      ζ hζ
    simpa only [hf_0] using heq
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz_lt
  have heq := EReal.coe_eq_coe_iff.1 (hf_ball z hz_ball)
  dsimp only [f] at heq
  rwa [hι_eq] at heq

end WitnessAndRigidity

/-! ### Main theorems: separation of `c*(Ω)` and `c⁰(Ω)` on a pseudoconvex domain -/

section MainTheorems

/-- For every `n ≥ 2`, there exist a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` and a nonempty open subset `ω ⊆ Ω` such that:
1. `Ω` admits a locally bounded plurisubharmonic function
   `φ : EuclideanSpace ℂ (Fin n) → EReal` that is strictly negative on `Ω`, bounded from below
   on `Ω` by a finite constant, and strictly plurisubharmonic on `ω`;
2. every continuous plurisubharmonic function `ψ : EuclideanSpace ℂ (Fin n) → ℝ` with `ψ < 0` on
   `Ω` is constant on `ω`;
3. `Disjoint ω (pshCoreLocBounded Ω)`, `ω ⊆ pshCoreSmooth 0 Ω`,
   `pshCoreLocBounded Ω ⊂ pshCoreSmooth 0 Ω`, and `pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω`. -/
theorem theorem_locboundedC0_bounded {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (ω₀ : Set (EuclideanSpace ℂ (Fin n))),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsOpen ω₀ ∧ ω₀.Nonempty ∧ ω₀ ⊆ Ω ∧
      (∃ φ : EuclideanSpace ℂ (Fin n) → EReal,
        IsPlurisubharmonicOn φ Ω ∧
        IsLocallyBoundedOn φ Ω ∧
        (∀ p ∈ Ω, φ p < (0 : EReal)) ∧
        (∃ m : ℝ, ∀ p ∈ Ω, (m : EReal) ≤ φ p) ∧
        IsStrictlyPlurisubharmonicOn φ ω₀) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
        IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal)) Ω →
        ContinuousOn ψ Ω →
        (∀ p ∈ Ω, ψ p < 0) →
        ∃ c : ℝ, ∀ p ∈ ω₀, ψ p = c) ∧
      Disjoint ω₀ (pshCoreLocBounded Ω) ∧
      ω₀ ⊆ pshCoreSmooth 0 Ω ∧
      pshCoreLocBounded Ω ⊂ pshCoreSmooth 0 Ω ∧
      pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_sec2 hn
  obtain ⟨θ, _, hθ_dense⟩ := exists_dense_seq_Icc_two_pi
  obtain ⟨δ, hδ_pos, _, hσ_psh, hσ_abs⟩ := exists_weights_logPotential_abs_lt_one θ
  obtain ⟨w₀, hw₀⟩ := exists_norm_eq_in_tail hn (by norm_num : (0 : ℝ) ≤ 2)
  let Ω₀ := sec2Sublevel hn (circleApproxPt θ) δ w₀
  let Ω := sec2Domain hn (circleApproxPt θ) δ w₀
  let ω₀ := sec2OpenSet hn
  have hΩ_pconv : IsPseudoconvex Ω :=
    (isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec2Pot hn θ hσ_psh w₀) 4).connectedComponentIn 0
  have hΩ_open : IsOpen Ω := hΩ_pconv.isOpen
  have hpoly_Ω := closedPolydisc_subset_sec2Domain hn θ hσ_abs hw₀
  have h0_Ω₀ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₀ :=
    connectedComponentIn_subset Ω₀ 0
      (hpoly_Ω ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩,
        map_zero _⟩)
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.2 h0_Ω₀
  have hω_open : IsOpen ω₀ := isOpen_sec2OpenSet hn
  have hω_ne : ω₀.Nonempty := nonempty_sec2OpenSet hn
  have hω_sub : ω₀ ⊆ Ω := sec2OpenSet_subset_domain hn θ hσ_abs hw₀
  obtain ⟨φ, hφ_psh, hφ_lb, hφ_neg, hφ_bdd_lb, hφ_strict⟩ :=
    exists_bounded_locBounded_psh_strictlyPsh hn θ hσ_psh hσ_abs hw₀
  have hpart2 : ∀ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
      IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal)) Ω →
      ContinuousOn ψ Ω → (∀ p ∈ Ω, ψ p < 0) → ∃ c : ℝ, ∀ p ∈ ω₀, ψ p = c :=
    fun _ hψ_psh hψ_cont hψ_neg ↦
      const_on_annulus_of_continuous_psh_neg hn hθ_dense hδ_pos hσ_psh hσ_abs hw₀
        hψ_psh hψ_cont hψ_neg
  have hdisj : Disjoint ω₀ (pshCoreLocBounded Ω) := by
    rw [pshCoreLocBounded_def]
    exact disjoint_pshCoreWith_of_exists_strictlyPsh_of_ne_bot hω_open hω_sub hφ_psh
      hφ_lb ⟨0, fun p hp ↦ (hφ_neg p hp).le⟩ (fun p hp ↦ hφ_lb.ne_bot (hω_sub hp)) hφ_strict
  have hsub_core0 : ω₀ ⊆ pshCoreSmooth 0 Ω := by
    rw [pshCoreSmooth_def]
    refine subset_pshCoreWith_of_forall_constOn hω_open hω_sub
      (fun _ c ⟨f, hf, heq⟩ ↦ ⟨fun p ↦ f p + c, by
        rw [WithTop.coe_zero, contDiffOn_zero] at hf ⊢
        exact hf.add continuousOn_const,
        fun p hp ↦ by dsimp only; rw [heq hp, EReal.coe_add]⟩)
      fun ψE hψE ⟨f, hf_c0, heq⟩ hlt0 ↦ ?_
    rw [WithTop.coe_zero, contDiffOn_zero] at hf_c0
    obtain ⟨c, hc⟩ := hpart2 f (hψE.congr heq) hf_c0 fun p hp ↦
      EReal.coe_lt_coe_iff.1 ((heq hp).symm.trans_lt (hlt0 p hp))
    exact ⟨(c : EReal), fun p hp ↦ (heq (hω_sub hp)).trans (congrArg ((↑) : ℝ → EReal) (hc p hp))⟩
  have hne_cores : pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω := fun heq ↦ by
    obtain ⟨p₀, hp₀⟩ := hω_ne
    exact disjoint_left.1 hdisj hp₀ (heq ▸ hsub_core0 hp₀)
  have hssub : pshCoreLocBounded Ω ⊂ pshCoreSmooth 0 Ω :=
    ssubset_iff_subset_ne.2 ⟨pshCoreLocBounded_subset_pshCoreSmooth_zero hΩ_open, hne_cores⟩
  exact ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_lb, hφ_neg, hφ_bdd_lb, hφ_strict⟩,
    hpart2, hdisj, hsub_core0, hssub, hne_cores⟩

/-- For every `n ≥ 2`, there exist a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` and a nonempty open subset `ω ⊆ Ω` such that:
1. there exists a locally bounded plurisubharmonic function
   `φ : EuclideanSpace ℂ (Fin n) → EReal` on `Ω` with `φ < 0` on `Ω` that is strictly
   plurisubharmonic on `ω`;
2. every continuous plurisubharmonic function `ψ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` with
   `ψ < 0` on `Ω` is constant on `ω`;
and in particular `pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω`. -/
theorem theorem_locboundedC0 {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (ω₀ : Set (EuclideanSpace ℂ (Fin n))),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsOpen ω₀ ∧ ω₀.Nonempty ∧ ω₀ ⊆ Ω ∧
      (∃ φ : EuclideanSpace ℂ (Fin n) → EReal,
        IsPlurisubharmonicOn φ Ω ∧
        IsLocallyBoundedOn φ Ω ∧
        (∀ p ∈ Ω, φ p < (0 : EReal)) ∧
        IsStrictlyPlurisubharmonicOn φ ω₀) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
        IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal)) Ω →
        ContinuousOn ψ Ω →
        (∀ p ∈ Ω, ψ p < 0) →
        ∃ c : ℝ, ∀ p ∈ ω₀, ψ p = c) ∧
      pshCoreLocBounded Ω ≠ pshCoreSmooth 0 Ω := by
  obtain ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_lb, hφ_neg, _, hφ_strict⟩, hpart2, _, _, _, hne⟩ :=
    theorem_locboundedC0_bounded hn
  exact ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_lb, hφ_neg, hφ_strict⟩, hpart2, hne⟩

end MainTheorems

end Papers.arxiv_2104_14448
