module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Michael Lingzhi Li,
   "Stochastic Cutting Planes for Data-Driven Optimization", arXiv:2103.02506,
   https://arxiv.org/abs/2103.02506. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
public import PaperLib.Probability.Concentration.Serfling
public import Papers.arxiv_2103_02506.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Cutting-Plane Convergence Repair, Non-Vacuity, and Refutations

Formalizes the Section 3 and Appendix B results for
`Stochastic_Cutting_Planes.tex` (`arXiv:2103.02506`):
repaired `lem:feasibility` (`lem_feasibility_repaired`) with literal counterexamples, finite
pure-integer Algorithm 1 convergence, standing-hypothesis non-vacuity via Serfling's inequality,
and `0`-`sorry` standard-Lean-axioms refutations of `theo:convergence` and `lem:lower_bound`.

## Main declarations

* `Papers.«arxiv-2103.02506».lem_feasibility_repaired`
* `Papers.«arxiv-2103.02506».not_lem_feasibility_literal_k1`
* `Papers.«arxiv-2103.02506».not_lem_feasibility_literal_no_max_lb`
* `Papers.«arxiv-2103.02506».deterministic_cutting_plane_first_termination_optimal`
* `Papers.«arxiv-2103.02506».deterministic_cutting_plane_pure_integer_converges`
* `Papers.«arxiv-2103.02506».standing_assumptions_nonvacuous`
* `Papers.«arxiv-2103.02506».not_theo_convergence_nonconvex_theta`
* `Papers.«arxiv-2103.02506».not_theo_convergence_no_cq`
* `Papers.«arxiv-2103.02506».not_theo_convergence_optimality_tail`
* `Papers.«arxiv-2103.02506».not_lem_lower_bound_literal`

## Source correspondence

* `Stochastic_Cutting_Planes.tex`, Section 3 (`\label{alg:cutting_plane_full}`,
  `\label{alg:cutting_plane_sto}`, `\label{theo:convergence}`) and Appendix B
  (`\label{app:theo_converge_proof}`, `\label{lem:feasibility}`, `\label{lem:lower_bound}`).

## Formalization notes

* `\label{lem:feasibility}` omits `K ≥ 2` (`1 ≤ T`) and `max lb`.
* `\label{theo:convergence}` fails under Assumptions 1–3 from non-convex `Θ`, lack of Slater CQ,
  and `K = 2` optimality-gap tail failure against `1 - (2K + 1) * exp (...)`.
* `\label{lem:lower_bound}` fails for every `D > 0` on the same `K = 2` instance.
-/

public section

namespace Papers.arxiv_2103_02506

open Finset MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace

/-! ### Private Euclidean Calculus, Convexity, and Sampling Helpers -/

section Helpers

private lemma convexOn_quad_coord {d : ℕ} (k : Fin d) (α β : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (α * x.ofLp k + β) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : α * (a * x.ofLp k + b * y.ofLp k) + β =
      a * (α * x.ofLp k + β) + b * (α * y.ofLp k + β) := by linear_combination -β * hab
  rw [hlin]
  let u := α * x.ofLp k + β; let v := α * y.ofLp k + β
  have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    rw [show b = 1 - a by linarith]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private lemma convexOn_linear_coord {d : ℕ} (k : Fin d) (α β : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ α * x.ofLp k + β) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination -β * hab

private lemma isCompact_Icc_fin1 (a b : ℝ) :
    IsCompact {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 ∈ Set.Icc a b} := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0),
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
      (r := max |a| |b|)).subset fun θ hθ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_le.mpr ⟨by linarith [hθ.1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [hθ.2, le_abs_self b, le_max_right |a| |b|]⟩

private lemma convex_Icc_fin1 (a b : ℝ) :
    Convex ℝ {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 ∈ Set.Icc a b} := by
  rintro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at hx hy ⊢
  have hca : c₁ * a + c₂ * a = a := by linear_combination a * hsum
  have hcb : c₁ * b + c₂ * b = b := by linear_combination b * hsum
  exact ⟨hca ▸ add_le_add (mul_le_mul_of_nonneg_left hx.1 hc₁) (mul_le_mul_of_nonneg_left hy.1 hc₂),
    hcb ▸ add_le_add (mul_le_mul_of_nonneg_left hx.2 hc₁) (mul_le_mul_of_nonneg_left hy.2 hc₂)⟩

private lemma inner_basis_eucl {d : ℕ} (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (Pi.single k (1 : ℝ)), v⟫_ℝ = v.ofLp k := by
  simp [PiLp.inner_apply]

private lemma norm_basis_eucl {d : ℕ} (k : Fin d) :
    ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

private lemma hasGradientAt_comp_coord {d : ℕ} (k : Fin d) {φ : ℝ → ℝ} {φ' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : HasDerivAt φ φ' (x.ofLp k)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y.ofLp k))
      (φ' • WithLp.toLp 2 (Pi.single k (1 : ℝ))) x := by
  let ek : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp k : ℝ))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ek) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp k : ℝ)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ek := by
      ext y; simp [ek, PiLp.inner_apply]
    rw [hfun]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ek).hasFDerivAt
  have hcomp := hφ.hasFDerivAt.comp x hcoord
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ φ').comp
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ek) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (φ' • ek) := by
    ext v; simp [ek, PiLp.inner_apply, mul_comm]
  rw [heq] at hcomp; exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

private lemma hasGradientAt_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin d)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.1 hf).add (hasGradientAt_iff_hasFDerivAt.1 hg)

private lemma assRandom_zero_of_const_f {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m)
    (hn : P.n ≤ N) (hconst : ∀ S : Finset (Fin N), P.f S = P.f Finset.univ) :
    AssRandom P 0 0 := by
  let _ := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hn)
  rw [assRandom_iff]
  intro z _ θ _ ε hε0 _
  have hset : ∀ E : Set (Finset (Fin N)), (∀ T, T ∈ E) →
      1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real E := fun E hE ↦ by
    rw [Set.eq_univ_iff_forall.mpr hE, probReal_univ]; linarith
  exact ⟨hset _ fun S ↦ by simp [hconst S], hset _ fun S ↦ by simp [hconst S]⟩

private lemma measureReal_uniformSubsetMeasure_congr {N n : ℕ}
    {E₁ E₂ : Set (Finset (Fin N))}
    (h : E₁ ∩ ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) =
      E₂ ∩ ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N)))) :
    (uniformSubsetMeasure (Fin N) n).real E₁ = (uniformSubsetMeasure (Fin N) n).real E₂ := by
  rw [uniformSubsetMeasure_def, Measure.real_def, Measure.real_def,
    ← uniformOn_inter_self ((Finset.univ : Finset (Fin N)).powersetCard n).finite_toSet,
    Set.inter_comm _ E₁, h, Set.inter_comm E₂ _,
    uniformOn_inter_self ((Finset.univ : Finset (Fin N)).powersetCard n).finite_toSet]

private def idx0 {n : ℕ} (hn : 1 ≤ n) : Fin (10 * n) := ⟨0, by omega⟩

private lemma exists_val0_iff {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (10 * n))) :
    (∃ i ∈ S, i.val = 0) ↔ idx0 hn ∈ S :=
  ⟨fun ⟨i, hi, hiv⟩ ↦ by convert hi; ext; exact hiv.symm, fun hi ↦ ⟨idx0 hn, hi, rfl⟩⟩

private lemma uniformSubsetMeasure_not_val0_eq {n : ℕ} (hn : 1 ≤ n) :
    (uniformSubsetMeasure (Fin (10 * n)) n).real
      {S : Finset (Fin (10 * n)) | ¬ ∃ i ∈ S, i.val = 0} = 9 / 10 := by
  classical
  let _ := isProbabilityMeasure_uniformSubsetMeasure
    (U := Fin (10 * n)) (by simpa using (by omega : n ≤ 10 * n))
  let A : Finset (Fin (10 * n)) := Finset.univ
  let B : Finset (Fin (10 * n)) := {idx0 hn}
  let X : Finset (Fin (10 * n)) → ℕ := fun S ↦ #(S ∩ B)
  have hpre : {S : Finset (Fin (10 * n)) | ∃ i ∈ S, i.val = 0} = X ⁻¹' {1} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, X, B]
    by_cases h0 : idx0 hn ∈ S <;> simp [exists_val0_iff hn S, h0]
  have hmap := Finset.map_card_inter_uniformOn_powersetCard A B n
  have hA : #A = 10 * n := by simp [A]
  have hAB : #(A ∩ B) = 1 := by simp [A, B]
  rw [hA, hAB] at hmap
  have hmem : (uniformSubsetMeasure (Fin (10 * n)) n).real
      {S : Finset (Fin (10 * n)) | ∃ i ∈ S, i.val = 0} = 1 / 10 := by
    rw [uniformSubsetMeasure_def, hpre, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset _ _)
        (measurableSet_singleton 1),
      ← Measure.real_def, hmap, TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega)]
    simp only [hn, ite_true, Nat.choose_self, Nat.cast_one, one_mul]
    have hchoose := Nat.add_one_mul_choose_eq (10 * n - 1) (n - 1)
    rw [show 10 * n - 1 + 1 = 10 * n by omega, show n - 1 + 1 = n by omega] at hchoose
    have hchooseR : (10 * (n : ℝ)) * ((10 * n - 1).choose (n - 1) : ℝ) =
        ((10 * n).choose n : ℝ) * (n : ℝ) := by exact_mod_cast hchoose
    have hden_ne : ((10 * n).choose n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; exact mul_right_cancel₀ hn_ne (by linarith)
  have hcompl : {S : Finset (Fin (10 * n)) | ¬ ∃ i ∈ S, i.val = 0} =
      ({S : Finset (Fin (10 * n)) | ∃ i ∈ S, i.val = 0})ᶜ := by ext S; simp
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, hmem]; norm_num

private lemma two_mul_exp_neg_mul_log_le {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : 1 ≤ C) :
    2 * Real.exp (-C * Real.log (2 / ε)) ≤ ε := by
  have h2ε : 0 < 2 / ε := div_pos zero_lt_two hε0
  have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hexp : Real.exp (-C * Real.log (2 / ε)) ≤ Real.exp (-Real.log (2 / ε)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcalc : 2 * Real.exp (-Real.log (2 / ε)) = ε := by
    rw [Real.exp_neg, Real.exp_log h2ε]; field_simp
  linarith

end Helpers

/-! ### Section 1: Repaired Cutting-Plane Feasibility and Literal Counterexamples -/

section Feasibility

/-- **Repaired cutting-plane feasibility bound**: if Algorithm 2 does not terminate before step
`T ≥ 1` and terminates at step `T`, then for every feasible `(zStar, θStar)`, under convexity and
differentiability of `g_j`, `P.f (S T) (joinState (zSeq T) (θSeq T))` is bounded above by
`max lb (etaStar P S zSeq θSeq (T + 1) _ zStar θStar)`. -/
theorem lem_feasibility_repaired {p₁ p₂ N m : ℕ} {P : DataDrivenMINLO p₁ p₂ N m}
    {z₀ : Fin p₁ → ℤ} {θ₀ : EuclideanSpace ℝ (Fin p₂)} {lb : ℝ}
    {S : ℕ → Finset (Fin N)} {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin p₂)}
    {ηSeq : ℕ → ℝ} {zStar : Fin p₁ → ℤ} {θStar : EuclideanSpace ℝ (Fin p₂)} {T : ℕ}
    (hconv : AssConvexity P)
    (hexec : IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq)
    (hfeas : IsFeasible P zStar θStar) (_hT : 1 ≤ T)
    (hnott : ∀ s < T, ¬ IsTerminationStep P S zSeq θSeq ηSeq s)
    (hterm : IsTerminationStep P S zSeq θSeq ηSeq T) :
    P.f (S T) (joinState (zSeq T) (θSeq T)) ≤
      max lb (etaStar P S zSeq θSeq (T + 1) (Nat.succ_pos T) zStar θStar) := by
  cases T with
  | zero => omega
  | succ t =>
    rw [isStochasticCuttingPlaneExec_iff] at hexec
    rw [isTerminationStep_iff] at hterm; rw [isFeasible_iff] at hfeas
    rw [assConvexity_iff] at hconv
    obtain ⟨hmaster, _⟩ := hexec.2.2.2 t fun s hs ↦ hnott s (Nat.lt_succ_of_le hs)
    rw [isMasterOpt_iff] at hmaster
    let η' : ℝ := max lb (etaStar P S zSeq θSeq (t + 2) (Nat.succ_pos (t + 1)) zStar θStar)
    have hmfeas : IsMasterFeasible P lb S zSeq θSeq (t + 1) zStar θStar η' := by
      rw [isMasterFeasible_iff]
      refine ⟨hfeas.1, hfeas.2.1, le_max_left _ _, fun i hi ↦
        (objCut_le_etaStar P S zSeq θSeq (Nat.succ_pos (t + 1)) (Nat.lt_succ_of_lt hi) zStar
          θStar).trans (le_max_right _ _), fun i _ j ↦ ?_⟩
      rw [conCut_def]
      have hsub := Optimization.inner_gradient_sub_le_of_convexOn (y := joinState zStar θStar)
        (hconv.2.2 j).2 (Set.mem_univ _) (Set.mem_univ _)
        ((hconv.2.2 j).1 (joinState (zSeq i) (θSeq i)))
      linarith [hfeas.2.2 j]
    exact hterm.1.trans (hmaster.2 zStar θStar η' hmfeas)

/-- **Counterexample to the literal cutting-plane feasibility lemma at `K = 1` (`T = 0`)**: even
under convexity, compactness with convex `Θ`, zero-noise concentration, `lb ≤ f`, and a feasible
warm start, terminating at `T = 0` (`K = 1`) satisfies
`etaStar < P.f (S 0) (joinState (zSeq 0) (θSeq 0))`. -/
theorem not_lem_feasibility_literal_k1 :
    ∃ (P : DataDrivenMINLO 1 0 1 0) (z₀ : Fin 1 → ℤ) (θ₀ : EuclideanSpace ℝ (Fin 0))
      (lb : ℝ) (S : ℕ → Finset (Fin 1)) (zSeq : ℕ → Fin 1 → ℤ)
      (θSeq : ℕ → EuclideanSpace ℝ (Fin 0)) (ηSeq : ℕ → ℝ)
      (zStar : Fin 1 → ℤ) (θStar : EuclideanSpace ℝ (Fin 0)),
      AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
        AssRandom P 0 0 ∧ AssRandomRepaired P 0 0 ∧
        IsOptimalSolution P zStar θStar ∧
        (∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) ∧
        IsFeasible P z₀ θ₀ ∧
        IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq ∧
        IsTerminationStep P S zSeq θSeq ηSeq 0 ∧
        etaStar P S zSeq θSeq 1 (Nat.succ_pos 0) zStar θStar <
          P.f (S 0) (joinState (zSeq 0) (θSeq 0)) := by
  let z₀ : Fin 1 → ℤ := fun _ ↦ 0; let z₁ : Fin 1 → ℤ := fun _ ↦ 1
  let P : DataDrivenMINLO 1 0 1 0 :=
    { Z := {z₀, z₁}, Theta := {0}, f := fun _ x ↦ (x.ofLp 0 - 1 / 2) ^ 2, g := Fin.elim0, n := 1 }
  let S : ℕ → Finset (Fin 1) := fun _ ↦ Finset.univ
  let zSeq : ℕ → Fin 1 → ℤ := fun _ ↦ z₀
  let θSeq : ℕ → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0; let ηSeq : ℕ → ℝ := fun _ ↦ 1 / 4
  refine ⟨P, z₀, 0, 1 / 4, S, zSeq, θSeq, ηSeq, z₁, 0, ?_⟩
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin (1 + 0)), HasGradientAt (P.f Finset.univ)
      ((2 * (x.ofLp 0 - 1 / 2)) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ))) x := fun x ↦ by
    dsimp [P]; simpa [mul_one, pow_one] using
      hasGradientAt_comp_coord (d := 1) 0 (((hasDerivAt_id _).sub_const (1 / 2 : ℝ)).pow 2)
        (x := x)
  have hconv : AssConvexity P := by
    rw [assConvexity_iff]
    exact ⟨fun x ↦ (hgrad x).hasFDerivAt.differentiableAt, by
      dsimp [P]
      simpa only [one_mul, ← sub_eq_add_neg] using convexOn_quad_coord (d := 1) 0 1 (-(1 / 2)),
      fun j ↦ Fin.elim0 j⟩
  have hrand := assRandom_zero_of_const_f P le_rfl (fun _ ↦ rfl)
  have hc0 : (joinState z₀ (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = 0 := by
    simpa [z₀] using joinState_castAdd z₀ (0 : EuclideanSpace ℝ (Fin 0)) 0
  have hc1 : (joinState z₁ (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = 1 := by
    simpa [z₁] using joinState_castAdd z₁ (0 : EuclideanSpace ℝ (Fin 0)) 0
  have hval : ∀ z ∈ P.Z, ∀ θ : EuclideanSpace ℝ (Fin 0), P.f Finset.univ (joinState z θ) = 1 / 4 :=
    fun z hz θ ↦ by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rw [Subsingleton.elim θ 0] <;>
        [simp [P, hc0]; simp [P, hc1]] <;> norm_num
  have hfeas₀ : IsFeasible P z₀ 0 := by
    rw [isFeasible_iff]; exact ⟨by simp [P], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩
  have hfeas₁ : IsFeasible P z₁ 0 := by
    rw [isFeasible_iff]; exact ⟨by simp [P], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩
  have hterm₀ : IsTerminationStep P S zSeq θSeq ηSeq 0 := (isTerminationStep_iff).mpr
    ⟨by change P.f Finset.univ (joinState z₀ 0) ≤ 1 / 4; rw [hval z₀ (by simp [P]) 0],
      fun j ↦ Fin.elim0 j⟩
  have hexec : IsStochasticCuttingPlaneExec P z₀ 0 (1 / 4) S zSeq θSeq ηSeq := by
    rw [isStochasticCuttingPlaneExec_iff]
    exact ⟨rfl, rfl, rfl, fun t ht ↦ absurd hterm₀ (ht 0 (Nat.zero_le t))⟩
  have heta : etaStar P S zSeq θSeq 1 (Nat.succ_pos 0) z₁ 0 <
      P.f (S 0) (joinState (zSeq 0) (θSeq 0)) := by
    simp only [etaStar_def, Finset.range_one, Finset.sup'_singleton, objCut_def, S, zSeq, θSeq]
    rw [(hgrad _).gradient, real_inner_smul_left, inner_basis_eucl, PiLp.sub_apply, hc0, hc1,
      hval z₀ (by simp [P]) 0]; norm_num
  exact ⟨hconv, by rw [assCompact_iff]; exact isCompact_singleton, convex_singleton 0, hrand,
    hrand.to_assRandomRepaired le_rfl le_rfl,
    by rw [isOptimalSolution_iff]; exact ⟨hfeas₁, fun z θ hz ↦ by
      rw [isFeasible_iff] at hz; rw [hval z₁ (by simp [P]) 0, hval z hz.1 θ]⟩,
    fun z θ hz ↦ by rw [isFeasible_iff] at hz; rw [hval z hz.1 θ], hfeas₀, hexec, hterm₀, heta⟩

/-- **Counterexample to the literal cutting-plane feasibility lemma at `K = 2` (`T = 1`) without
`max lb`**: even when `1 ≤ T`, convexity, compactness with convex `Θ`, repaired concentration
(`AssRandomRepaired P 2 2`), optimal solution existence, `lb ≤ f(·; [N])` everywhere, and a
feasible warm start hold, omitting `max lb` fails when a subsample cut falls below `lb`. -/
theorem not_lem_feasibility_literal_no_max_lb :
    ∃ (P : DataDrivenMINLO 1 0 2 0) (z₀ : Fin 1 → ℤ) (θ₀ : EuclideanSpace ℝ (Fin 0))
      (lb : ℝ) (S : ℕ → Finset (Fin 2)) (zSeq : ℕ → Fin 1 → ℤ)
      (θSeq : ℕ → EuclideanSpace ℝ (Fin 0)) (ηSeq : ℕ → ℝ)
      (zStar : Fin 1 → ℤ) (θStar : EuclideanSpace ℝ (Fin 0)),
      AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
        AssRandomRepaired P 2 2 ∧
        IsOptimalSolution P zStar θStar ∧
        (∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) ∧
        IsFeasible P z₀ θ₀ ∧
        IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq ∧
        (∀ s < 1, ¬ IsTerminationStep P S zSeq θSeq ηSeq s) ∧
        IsTerminationStep P S zSeq θSeq ηSeq 1 ∧
        etaStar P S zSeq θSeq 2 (Nat.succ_pos 1) zStar θStar <
          P.f (S 1) (joinState (zSeq 1) (θSeq 1)) := by
  let zStar : Fin 1 → ℤ := fun _ ↦ 0; let z₁ : Fin 1 → ℤ := fun _ ↦ 1
  let z₀ : Fin 1 → ℤ := fun _ ↦ 2
  let P : DataDrivenMINLO 1 0 2 0 :=
    { Z := {zStar, z₁, z₀}, Theta := {0}, g := Fin.elim0, n := 1,
      f := fun S x ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, (if i = 0 then x.ofLp 0 - 1 else 1 - x.ofLp 0) }
  let S : ℕ → Finset (Fin 2) := fun _ ↦ {0}
  let zSeq : ℕ → Fin 1 → ℤ := fun t ↦ if t = 0 then z₀ else z₁
  let θSeq : ℕ → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0; let ηSeq : ℕ → ℝ := fun _ ↦ 0
  refine ⟨P, z₀, 0, 0, S, zSeq, θSeq, ηSeq, zStar, 0, ?_⟩
  have hfuniv : P.f Finset.univ = fun _ ↦ 0 := by
    ext x; dsimp [P]; rw [Fin.sum_univ_two]; simp
  have hgrad_univ : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt (P.f Finset.univ) 0 x :=
    fun x ↦ by rw [hfuniv, hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 x
  have hf_single : ∀ (i₀ : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
      P.f {i₀} x = if i₀ = 0 then x.ofLp 0 - 1 else 1 - x.ofLp 0 := fun i₀ x ↦ by simp [P]
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (P.f {0}) ((1 : ℝ) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ))) x := fun x ↦ by
    rw [show P.f {0} = fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0 - 1 from funext (hf_single 0)]
    exact hasGradientAt_comp_coord (d := 1) 0 ((hasDerivAt_id _).sub_const (1 : ℝ)) (x := x)
  have hgrad1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (P.f {1}) ((-1 : ℝ) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ))) x := fun x ↦ by
    rw [show P.f {1} = fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - y.ofLp 0 from funext (hf_single 1)]
    simpa using hasGradientAt_comp_coord (d := 1) 0 ((hasDerivAt_id _).const_sub (1 : ℝ)) (x := x)
  have hconv : AssConvexity P := by
    rw [assConvexity_iff, hfuniv]
    exact ⟨differentiable_const 0, convexOn_const 0 convex_univ, fun j ↦ Fin.elim0 j⟩
  have hcoord : ∀ (z : Fin 1 → ℤ) (θ : EuclideanSpace ℝ (Fin 0)),
      (joinState z θ).ofLp 0 = (z 0 : ℝ) := fun z θ ↦ by simpa using joinState_castAdd z θ 0
  have hrand : AssRandomRepaired P 2 2 := by
    let _ := isProbabilityMeasure_uniformSubsetMeasure (U := Fin 2) (q := 1) (by decide)
    have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
      have h : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) :=
        (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
      rw [Real.log_pow] at h; norm_num at h; linarith
    rw [assRandomRepaired_iff]
    intro z hz θ _ ε hε0 hε1
    have hlog_le : (1 / 4 : ℝ) ≤ Real.log (2 / ε) :=
      hlog2.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hε0).mpr (by linarith)))
    have hsq_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) := by
      have h1 : (1 : ℝ) = 2 * Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rw [h1]; dsimp [P]; rw [Nat.cast_one, div_one]; gcongr
    have hsq_ge2 : (1 : ℝ) ≤
        2 * Real.sqrt ((((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) * Real.log (2 / ε) / (P.n : ℝ)) := by
      simpa using hsq_ge1
    have hT_bnd : ∀ T ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        |P.f T (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤ 1 ∧
        ‖∇ (P.f T) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤ 1 := fun T hT ↦ by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
      subst hi; rw [(hgrad_univ _).gradient, hfuniv, sub_zero, sub_zero]
      have hz_mem : z = zStar ∨ z = z₁ ∨ z = z₀ := by
        simpa [P, Finset.mem_insert, Finset.mem_singleton] using hz
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [hf_single 0, (hgrad0 _).gradient, norm_smul, Real.norm_eq_abs, abs_one, one_mul,
          norm_basis_eucl]
        refine ⟨?_, le_rfl⟩
        rw [hcoord]; rcases hz_mem with rfl | rfl | rfl <;> (dsimp [zStar, z₁, z₀]; norm_num)
      · rw [hf_single 1, (hgrad1 _).gradient, norm_smul, Real.norm_eq_abs, abs_neg, abs_one,
          one_mul, norm_basis_eucl]
        refine ⟨?_, le_rfl⟩
        rw [hcoord]; rcases hz_mem with rfl | rfl | rfl <;> (dsimp [zStar, z₁, z₀]; norm_num)
    have hall : ∀ E : Finset (Fin 2) → Prop,
        (∀ T ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1, E T) →
        1 - ε ≤ (uniformSubsetMeasure (Fin 2) 1).real {T | E T} := fun E hE ↦ by
      have hEq : {T | E T} ∩ ((Finset.univ : Finset (Fin 2)).powersetCard 1 : Set _) =
          Set.univ ∩ ((Finset.univ : Finset (Fin 2)).powersetCard 1 : Set _) := by
        ext T; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
          Finset.mem_coe, and_iff_right_iff_imp]; exact hE T
      rw [measureReal_uniformSubsetMeasure_congr hEq, probReal_univ]; linarith
    dsimp only [P] at hsq_ge1 hsq_ge2 ⊢
    exact ⟨hall _ fun T hT ↦ (hT_bnd T hT).1.trans hsq_ge1,
      hall _ fun T hT ↦ (hT_bnd T hT).2.trans hsq_ge2⟩
  have hfeas₀ : IsFeasible P z₀ 0 := by
    rw [isFeasible_iff]; exact ⟨by simp [P], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩
  have hopt : IsOptimalSolution P zStar 0 := by
    rw [isOptimalSolution_iff, isFeasible_iff, hfuniv]
    exact ⟨⟨by simp [P], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩, fun _ _ _ ↦ le_rfl⟩
  have hnot₀ : ¬ IsTerminationStep P S zSeq θSeq ηSeq 0 := by
    rw [isTerminationStep_iff]; rintro ⟨hle, _⟩
    dsimp only [S, zSeq, θSeq, ηSeq] at hle; rw [hf_single 0] at hle
    simp only [ite_true] at hle; rw [hcoord z₀ 0] at hle; simp [z₀] at hle
  have hterm₁ : IsTerminationStep P S zSeq θSeq ηSeq 1 := by
    rw [isTerminationStep_iff]; refine ⟨?_, fun j ↦ Fin.elim0 j⟩
    dsimp only [S, zSeq, θSeq, ηSeq]; simp only [one_ne_zero, ite_false]
    rw [hf_single 0, hcoord z₁ 0]; simp [z₁]
  have hexec : IsStochasticCuttingPlaneExec P z₀ 0 0 S zSeq θSeq ηSeq := by
    rw [isStochasticCuttingPlaneExec_iff]
    refine ⟨rfl, rfl, rfl, fun t ht ↦ ?_⟩
    cases t with
    | zero =>
      rw [isMasterOpt_iff, isNLPOpt_iff, isFeasible_iff]
      refine ⟨⟨⟨0, ?_⟩, fun _ _ _ hm ↦ (isMasterFeasible_iff.mp hm).2.2.1⟩,
        ⟨⟨by simp [P, zSeq], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩,
          fun θ' _ ↦ by rw [Subsingleton.elim θ' 0]⟩⟩
      rw [isMasterFeasible_iff]
      refine ⟨by simp [P, zSeq], Set.mem_singleton 0, le_rfl, fun i hi ↦ ?_,
        fun _ _ j ↦ Fin.elim0 j⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      dsimp only [S, zSeq, θSeq, ηSeq]
      simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rw [objCut_def, (hgrad0 _).gradient, hf_single 0, real_inner_smul_left, inner_basis_eucl,
        PiLp.sub_apply, hcoord z₀ 0, hcoord z₁ 0]
      simp [z₀, z₁]
    | succ t' => exact absurd hterm₁ (ht 1 (Nat.succ_le_succ (Nat.zero_le t')))
  have heta : etaStar P S zSeq θSeq 2 (Nat.succ_pos 1) zStar 0 <
      P.f (S 1) (joinState (zSeq 1) (θSeq 1)) := by
    have hlt_all : ∀ i < 2, objCut P (S i) (zSeq i) (θSeq i) zStar 0 ≤ -1 := fun i hi ↦ by
      dsimp only [S, zSeq, θSeq]
      rw [objCut_def, (hgrad0 _).gradient, hf_single 0, real_inner_smul_left, inner_basis_eucl,
        PiLp.sub_apply, hcoord _ 0, hcoord zStar 0]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [z₀, zStar]
      · simp [z₁, zStar]
    have hle_neg1 := etaStar_le_of_forall P S zSeq θSeq (Nat.succ_pos 1) hlt_all
    have hf1 : P.f (S 1) (joinState (zSeq 1) (θSeq 1)) = 0 := by
      dsimp only [S, zSeq, θSeq]; simp only [one_ne_zero, ite_false]
      rw [hf_single 0, hcoord z₁ 0]; simp [z₁]
    linarith
  exact ⟨hconv, by rw [assCompact_iff]; exact isCompact_singleton, convex_singleton 0, hrand, hopt,
    fun z θ _ ↦ by rw [hfuniv], hfeas₀, hexec,
    fun s hs ↦ by cases Nat.lt_one_iff.mp hs; exact hnot₀, hterm₁, heta⟩

end Feasibility

/-! ### Section 2: Deterministic Pure-Integer Cutting-Plane Convergence -/

section DeterministicPureInteger

/-- **Pure-integer deterministic cutting-plane optimality at first termination**: for `p₂ = 0`, if
the full-data cutting-plane execution starts at `z₀ ∈ P.Z` on a feasible instance with valid lower
bound `lb` and terminates for the first time at `T_min`, then `(zSeq T_min, θSeq T_min)` is an
optimal solution. -/
theorem deterministic_cutting_plane_first_termination_optimal
    {p₁ N m : ℕ} {P : DataDrivenMINLO p₁ 0 N m}
    {z₀ : Fin p₁ → ℤ} {θ₀ : EuclideanSpace ℝ (Fin 0)} {lb : ℝ}
    {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin 0)} {ηSeq : ℕ → ℝ} {T_min : ℕ}
    (hconv : AssConvexity P)
    (hexec : IsFullCuttingPlaneExec P z₀ θ₀ lb zSeq θSeq ηSeq)
    (hz₀ : z₀ ∈ P.Z) (hfeas : ∃ zF θF, IsFeasible P zF θF)
    (hlb : ∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ))
    (hnott : ∀ s < T_min, ¬ IsTerminationStep P (fun _ ↦ Finset.univ) zSeq θSeq ηSeq s)
    (hterm : IsTerminationStep P (fun _ ↦ Finset.univ) zSeq θSeq ηSeq T_min) :
    IsOptimalSolution P (zSeq T_min) (θSeq T_min) := by
  rw [isFullCuttingPlaneExec_iff, isStochasticCuttingPlaneExec_iff] at hexec
  rw [isTerminationStep_iff] at hterm; rw [isOptimalSolution_iff]
  cases T_min with
  | zero =>
    obtain ⟨_, θF, hfeasF⟩ := hfeas; rw [isFeasible_iff] at hfeasF
    refine ⟨(isFeasible_iff).mpr ⟨hexec.1 ▸ hz₀, hexec.2.1 ▸ (Subsingleton.elim θ₀ θF ▸
      hfeasF.2.1), by simpa [hexec.1, hexec.2.1] using hterm.2⟩, fun z θ hzθ ↦ ?_⟩
    exact (show P.f Finset.univ (joinState (zSeq 0) (θSeq 0)) ≤ lb by
      simpa [hexec.2.2.1] using hterm.1).trans (hlb z θ hzθ)
  | succ t =>
    obtain ⟨hmaster, _⟩ := hexec.2.2.2 t fun s hs ↦ hnott s (Nat.lt_succ_of_le hs)
    obtain ⟨θMaster, hm⟩ := (isMasterOpt_iff.mp hmaster).1
    rw [isMasterFeasible_iff] at hm
    refine ⟨(isFeasible_iff).mpr ⟨hm.1, Subsingleton.elim (θSeq (t + 1)) θMaster ▸ hm.2.1,
      hterm.2⟩, fun z θ hzθ ↦ ?_⟩
    have hrep := lem_feasibility_repaired hconv (isStochasticCuttingPlaneExec_iff.mpr hexec)
      hzθ (Nat.succ_pos t) hnott (isTerminationStep_iff.mpr hterm)
    rw [assConvexity_iff] at hconv
    have heta_le : etaStar P (fun _ ↦ Finset.univ) zSeq θSeq (t + 2)
        (Nat.succ_pos (t + 1)) z θ ≤ P.f Finset.univ (joinState z θ) := by
      refine etaStar_le_of_forall _ _ _ _ _ fun i _ ↦ ?_
      rw [objCut_def]
      linarith [Optimization.inner_gradient_sub_le_of_convexOn (y := joinState z θ)
        hconv.2.1 (Set.mem_univ _) (Set.mem_univ _) (hconv.1 (joinState (zSeq i) (θSeq i)))]
    exact hrep.trans (max_le (hlb z θ hzθ) heta_le)

/-- **Pure-integer deterministic cutting-plane finite convergence**: for `p₂ = 0`, under convexity
with `z₀ ∈ P.Z`, feasibility, and a valid lower bound `lb`, the full-data cutting-plane algorithm
terminates in at most `P.Z.card` steps, and at its first termination step `T_min ≤ P.Z.card`
returns an optimal solution. -/
theorem deterministic_cutting_plane_pure_integer_converges
    {p₁ N m : ℕ} {P : DataDrivenMINLO p₁ 0 N m}
    {z₀ : Fin p₁ → ℤ} {θ₀ : EuclideanSpace ℝ (Fin 0)} {lb : ℝ}
    {zSeq : ℕ → Fin p₁ → ℤ} {θSeq : ℕ → EuclideanSpace ℝ (Fin 0)} {ηSeq : ℕ → ℝ}
    (hconv : AssConvexity P)
    (hexec : IsFullCuttingPlaneExec P z₀ θ₀ lb zSeq θSeq ηSeq)
    (hz₀ : z₀ ∈ P.Z) (hfeas : ∃ zF θF, IsFeasible P zF θF)
    (hlb : ∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) :
    (∃ T ≤ P.Z.card, IsTerminationStep P (fun _ ↦ Finset.univ) zSeq θSeq ηSeq T) ∧
      ∀ T_min : ℕ,
        (∀ s < T_min, ¬ IsTerminationStep P (fun _ ↦ Finset.univ) zSeq θSeq ηSeq s) →
        IsTerminationStep P (fun _ ↦ Finset.univ) zSeq θSeq ηSeq T_min →
        T_min ≤ P.Z.card ∧ IsOptimalSolution P (zSeq T_min) (θSeq T_min) := by
  have hexec' := isStochasticCuttingPlaneExec_iff.mp (isFullCuttingPlaneExec_iff.mp hexec)
  have hexists : ∃ T ≤ P.Z.card,
      IsTerminationStep P (fun _ ↦ Finset.univ) zSeq θSeq ηSeq T := by
    by_contra! hnone
    have hmaps : ∀ k ∈ Finset.range (P.Z.card + 1), zSeq k ∈ P.Z := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      cases k with
      | zero => exact hexec'.1 ▸ hz₀
      | succ t =>
        exact (isMasterFeasible_iff.mp (isMasterOpt_iff.mp
          (hexec'.2.2.2 t fun s hs ↦ hnone s (by omega)).1).1.choose_spec).1
    obtain ⟨a, ha, b, hb, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Finset.card_range]; exact Nat.lt_succ_self _) hmaps
    rw [Finset.mem_range] at ha hb
    wlog hab : a < b generalizing a b
    · exact this b hb a ha hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
    obtain ⟨θMaster, hm⟩ :=
      (isMasterOpt_iff.mp (hexec'.2.2.2 (b - 1) fun s hs ↦ hnone s (by omega)).1).1
    rw [Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le a) hab), isMasterFeasible_iff] at hm
    have hobj := hm.2.2.2.1 a hab; have hcon := hm.2.2.2.2 a hab
    have hθ₁ : θMaster = θSeq a := Subsingleton.elim _ _
    have hθ₂ : θSeq b = θSeq a := Subsingleton.elim _ _
    rw [heq, hθ₁, objCut_self] at hobj
    refine hnone b (by omega) ((isTerminationStep_iff).mpr ⟨by simpa [heq, hθ₂] using hobj, ?_⟩)
    intro j; have hj := hcon j; rwa [← heq, hθ₁, conCut_self, heq, ← hθ₂] at hj
  refine ⟨hexists, fun T_min hnott hterm ↦ ?_⟩
  obtain ⟨T, hT_le, hT_term⟩ := hexists
  have hT_min_le : T_min ≤ T := by by_contra! hlt; exact hnott T hlt hT_term
  exact ⟨hT_min_le.trans hT_le,
    deterministic_cutting_plane_first_termination_optimal hconv hexec hz₀ hfeas hlb hnott hterm⟩

end DeterministicPureInteger

/-! ### Section 3: Non-Vacuity Witness for Standing Assumptions -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity witness**: constructs an explicit `DataDrivenMINLO 1 1 4 1`
instance with `Z = {0, 1}`, convex compact `Θ = [-1, 1]`, nonlinear constraint
`g 0 x = (x 1)^2 - 1/4 ≤ 0`, sample-varying objective `f`, and subsample size `n = 2`, proving
`AssConvexity`, `AssCompact`, `Convex ℝ P.Theta`, `AssRandomRepaired` (via Serfling's inequality),
optimal solution existence, and strict Slater feasibility. -/
theorem standing_assumptions_nonvacuous :
    let c : Fin 4 → ℝ := fun i ↦ if i.val % 2 = 0 then 1 else -1
    let z₀ : Fin 1 → ℤ := fun _ ↦ 0; let z₁ : Fin 1 → ℤ := fun _ ↦ 1
    let P : DataDrivenMINLO 1 1 4 1 :=
      { Z := {z₀, z₁}
        Theta := {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1}
        f := fun S x ↦ (x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1) ^ 2 +
          ((S.card : ℝ)⁻¹ * ∑ i ∈ S, c i) * x.ofLp 1
        g := fun _ x ↦ (x.ofLp 1) ^ 2 - 1 / 4
        n := 2 }
    AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
      (∃ M M', 0 ≤ M ∧ 0 ≤ M' ∧ AssRandomRepaired P M M') ∧
      (∃ z θ, IsOptimalSolution P z θ) ∧
      (∃ z θ, IsFeasible P z θ ∧ ∀ j, P.g j (joinState z θ) < 0) := by
  intro c z₀ z₁ P
  have hsum_c : ∑ i : Fin 4, c i = 0 := by rw [Fin.sum_univ_four]; norm_num [c]
  have hc_bnd : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (-1 : ℝ) ≤ c i ∧ c i ≤ 1 := fun i _ ↦ by
    fin_cases i <;> norm_num [c]
  have hf_grad : ∀ (S : Finset (Fin 4)) (x : EuclideanSpace ℝ (Fin (1 + 1))),
      HasGradientAt (P.f S)
        ((2 * (x.ofLp 0 - 1 / 2)) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) +
          (2 * x.ofLp 1 + (S.card : ℝ)⁻¹ * ∑ i ∈ S, c i) •
            WithLp.toLp 2 (Pi.single 1 (1 : ℝ))) x := fun S x ↦ by
    have h0 := hasGradientAt_comp_coord (d := 2) 0 (((hasDerivAt_id _).sub_const (1 / 2 : ℝ)).pow 2)
      (x := x)
    have h1 := hasGradientAt_comp_coord (d := 2) 1
      (((hasDerivAt_id _).pow 2).add ((hasDerivAt_id _).const_mul ((S.card : ℝ)⁻¹ * ∑ i ∈ S, c i)))
      (x := x)
    convert hasGradientAt_add h0 h1 using 1
    · ext y; simp [P, add_assoc]
    · simp [pow_one, mul_comm]
  have hg_grad : ∀ x : EuclideanSpace ℝ (Fin (1 + 1)),
      HasGradientAt (P.g 0) ((2 * x.ofLp 1) • WithLp.toLp 2 (Pi.single 1 (1 : ℝ))) x := fun x ↦ by
    dsimp [P]; simpa [mul_one, pow_one] using
      hasGradientAt_comp_coord (d := 2) 1 (((hasDerivAt_id _).pow 2).sub_const (1 / 4 : ℝ)) (x := x)
  have hconv : AssConvexity P := by
    rw [assConvexity_iff]
    have hfu : P.f Finset.univ = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1) ^ 2 := by ext x; simp [P, hsum_c]
    have h0 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0 - 1 / 2) ^ 2) := by
      simpa only [one_mul, ← sub_eq_add_neg] using convexOn_quad_coord (d := 2) 0 1 (-(1 / 2))
    have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 1) ^ 2) := by
      simpa only [one_mul, add_zero] using convexOn_quad_coord (d := 2) 1 1 0
    refine ⟨fun x ↦ (hf_grad Finset.univ x).hasFDerivAt.differentiableAt, hfu ▸ h0.add h1,
      fun j ↦ ⟨fun x ↦ by fin_cases j; exact (hg_grad x).hasFDerivAt.differentiableAt, by
        fin_cases j; dsimp [P]
        rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 ^ 2 - 1 / 4) =
          (fun x ↦ x.ofLp 1 ^ 2 + -(1 / 4)) from funext fun _ ↦ sub_eq_add_neg _ _]
        exact h1.add_const (-(1 / 4) : ℝ)⟩⟩
  have hrand : AssRandomRepaired P 2 2 := by
    let _ := isProbabilityMeasure_uniformSubsetMeasure (U := Fin 4) (q := 2) (by decide)
    rw [assRandomRepaired_iff]
    intro z _ θ hθ ε hε0 hε1
    have hθ_abs : |θ.ofLp 0| ≤ 1 := abs_le.mpr hθ
    have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    let r : ℝ := 2 * Real.sqrt (Real.log (2 / ε) / 2)
    have hbd : 2 * Real.exp (-2 * (2 * r) ^ 2 / (2 * (1 - (-1 : ℝ)) ^ 2 * (1 - (2 - 1) / 4))) ≤
        ε := by
      have hsq : r ^ 2 = 2 * Real.log (2 / ε) := by
        dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [show -2 * (2 * r) ^ 2 / (2 * (1 - (-1 : ℝ)) ^ 2 * (1 - (2 - 1) / 4)) =
          -(8 / 3 : ℝ) * Real.log (2 / ε) by rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring, hsq]; ring]
      exact two_mul_exp_neg_mul_log_le hε0 hε1 (by norm_num)
    have hEq : ({S : Finset (Fin 4) | |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i| ≤ r})ᶜ =
        {S : Finset (Fin 4) | r < |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i|} := by ext S; simp [not_le]
    have hcongr : (uniformSubsetMeasure (Fin 4) 2).real
        {S | r < |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i|} =
        (uniformSubsetMeasure (Fin 4) 2).real
          {S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 |
            2 * r < |∑ i ∈ S, c i - 2 * ((∑ i ∈ Finset.univ, c i) /
              ((Finset.univ : Finset (Fin 4)).card : ℝ))|} := by
      refine measureReal_uniformSubsetMeasure_congr ?_; ext S
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
        hsum_c, zero_div, mul_zero, sub_zero]
      refine ⟨fun ⟨hSlt, hS⟩ ↦ ⟨⟨hS, ?_⟩, hS⟩, fun ⟨⟨hS, hSlt⟩, _⟩ ↦ ⟨?_, hS⟩⟩ <;>
        [rw [hS.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹)] at hSlt;
         rw [hS.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹)]] <;>
        linarith
    have htail := ProbabilityTheory.powersetCard_serfling_tail_lt
      (A := (Finset.univ : Finset (Fin 4))) (s := 2) (by norm_num) (by norm_num)
      (a := -1) (b := 1) (by norm_num) hc_bnd (r := 2 * r) (by positivity)
    have havg : 1 - ε ≤ (uniformSubsetMeasure (Fin 4) 2).real
        {S | |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i| ≤ r} := by
      have hcompl : 1 - (uniformSubsetMeasure (Fin 4) 2).real
          {S | |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i| ≤ r} =
          (uniformSubsetMeasure (Fin 4) 2).real {S | r < |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i|} := by
        rw [← hEq, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      have hle_tail : (uniformSubsetMeasure (Fin 4) 2).real
          {S | r < |(S.card : ℝ)⁻¹ * ∑ i ∈ S, c i|} ≤ ε := by
        rw [hcongr, uniformSubsetMeasure_def]
        refine le_trans ?_ (htail.trans (by simpa using hbd))
        exact measureReal_mono (fun _ hS ↦ by simpa using hS.2) (measure_ne_top _ _)
      linarith
    refine ⟨havg.trans (measureReal_mono (fun S hS ↦ ?_) (measure_ne_top _ _)),
      havg.trans (measureReal_mono (fun S hS ↦ ?_) (measure_ne_top _ _))⟩
    · change |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤ r
      have h1 : (joinState z θ).ofLp 1 = θ.ofLp 0 := joinState_natAdd z θ 0
      rw [show P.f S (joinState z θ) - P.f Finset.univ (joinState z θ) =
          ((S.card : ℝ)⁻¹ * ∑ i ∈ S, c i) * θ.ofLp 0 by
        simp only [P, hsum_c, mul_zero, zero_mul, add_zero, h1]; ring, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hθ_abs).trans hS
    · change ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
        2 * Real.sqrt ((((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * Real.log (2 / ε) / 2)
      rw [(hf_grad S _).gradient, (hf_grad Finset.univ _).gradient, hsum_c, mul_zero, add_zero,
        add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_basis_eucl, mul_one]
      exact hS.trans (by dsimp [r]; gcongr; exact le_mul_of_one_le_left hlog_nn (by norm_num))
  have hc1_0 : (joinState z₀ (0 : EuclideanSpace ℝ (Fin 1))).ofLp 1 = 0 := by
    simpa using joinState_natAdd z₀ (0 : EuclideanSpace ℝ (Fin 1)) 0
  have hfeas0 : IsFeasible P z₀ 0 := by
    rw [isFeasible_iff]
    refine ⟨by simp [P], ?_, fun j ↦ by fin_cases j; simp only [P, hc1_0]; norm_num⟩
    simp only [P, Set.mem_ofPred_eq, PiLp.zero_apply, Set.mem_Icc]; norm_num
  have hopt : ∃ z θ, IsOptimalSolution P z θ := by
    refine ⟨z₀, 0, (isOptimalSolution_iff).mpr ⟨hfeas0, fun z θ hzθ ↦ ?_⟩⟩
    rw [isFeasible_iff] at hzθ
    have hc0_0 : (joinState z₀ (0 : EuclideanSpace ℝ (Fin 1))).ofLp 0 = 0 := by
      simpa [z₀] using joinState_castAdd z₀ (0 : EuclideanSpace ℝ (Fin 1)) 0
    have hval0 : P.f Finset.univ (joinState z₀ (0 : EuclideanSpace ℝ (Fin 1))) = 1 / 4 := by
      simp only [P, hc0_0, hc1_0, hsum_c]; norm_num
    have hx0_sq : ((joinState z θ).ofLp 0 - 1 / 2) ^ 2 = 1 / 4 := by
      have hz_mem := hzθ.1; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl
      · have h0 : (joinState z₀ θ).ofLp 0 = 0 := by simpa [z₀] using joinState_castAdd z₀ θ 0
        rw [h0]; norm_num
      · have h0 : (joinState z₁ θ).ofLp 0 = 1 := by simpa [z₁] using joinState_castAdd z₁ θ 0
        rw [h0]; norm_num
    rw [hval0]; simp only [P, hsum_c, mul_zero, zero_mul, add_zero, hx0_sq]
    linarith [sq_nonneg ((joinState z θ).ofLp 1)]
  exact ⟨hconv, by rw [assCompact_iff]; exact isCompact_Icc_fin1 (-1) 1, convex_Icc_fin1 (-1) 1,
    ⟨2, 2, by norm_num, by norm_num, hrand⟩, hopt,
    ⟨z₀, 0, hfeas0, fun j ↦ by fin_cases j; simp only [P, hc1_0]; norm_num⟩⟩

end NonVacuity

/-! ### Section 4: Counterexamples to `theo:convergence` from Non-Convex `Θ` and Lack of CQ -/

section StructuralRefutations

private lemma fin0_never_terminates {m : ℕ} (P : DataDrivenMINLO 0 1 1 m) (lb C : ℝ)
    (S : ℕ → Finset (Fin 1)) (zSeq : ℕ → Fin 0 → ℤ) (θSeq : ℕ → EuclideanSpace ℝ (Fin 1))
    (ηSeq : ℕ → ℝ) (hexec : IsStochasticCuttingPlaneExec P 0 0 lb S zSeq θSeq ηSeq)
    (hinit : lb < P.f (S 0) (joinState 0 0))
    (hnlp0 : ∀ t z θ, (∀ s ≤ t, ¬ IsTerminationStep P S zSeq θSeq ηSeq s) →
      IsNLPOpt P (S (t + 1)) z θ → θ = 0)
    (hcut : ∀ t, (∀ i < t + 1, θSeq i = 0) →
      ∃ z' θ', IsMasterFeasible P lb S zSeq θSeq (t + 1) z' θ' C)
    (hlt : ∀ t, C < P.f (S (t + 1)) (joinState (zSeq (t + 1)) 0)) :
    ∀ t : ℕ, ¬ IsTerminationStep P S zSeq θSeq ηSeq t := by
  rw [isStochasticCuttingPlaneExec_iff] at hexec
  have hind : ∀ k : ℕ, θSeq k = 0 ∧ ¬ IsTerminationStep P S zSeq θSeq ηSeq k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨hexec.2.1, ?_⟩
        rw [isTerminationStep_iff]; rintro ⟨hle, _⟩
        rw [hexec.1, hexec.2.1, hexec.2.2.1, Subsingleton.elim (0 : Fin 0 → ℤ) 0] at hle
        linarith
      | succ t =>
        obtain ⟨hmaster, hnlp⟩ := hexec.2.2.2 t fun s hs ↦ (ih s (Nat.lt_succ_of_le hs)).2
        have hθ : θSeq (t + 1) = 0 :=
          hnlp0 t (zSeq (t + 1)) (θSeq (t + 1)) (fun s hs ↦ (ih s (Nat.lt_succ_of_le hs)).2) hnlp
        obtain ⟨z', θ', hmfeas⟩ := hcut t fun i hi ↦ (ih i hi).1
        have hη : ηSeq (t + 1) ≤ C := (isMasterOpt_iff.mp hmaster).2 z' θ' C hmfeas
        refine ⟨hθ, ?_⟩
        rw [isTerminationStep_iff]; rintro ⟨hle, _⟩; rw [hθ] at hle; linarith [hlt t]
  exact fun t ↦ (hind t).2

/-- **Refutation of `theo:convergence` under non-convex compact `Θ`**: for `p₁ = 0, p₂ = 1,
N = 1, m = 0`, `Θ = {0, 2 • e₀}`, `f _ x = (x 0 - 1)^2 + x 0 / 100`, `lb = -10`, and `θ₀ = 0`,
all standing assumptions hold, an explicit valid execution trace exists, and every valid
execution trace fails to terminate at every step `t`. -/
theorem not_theo_convergence_nonconvex_theta :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    let P : DataDrivenMINLO 0 1 1 0 :=
      { Z := {0}, Theta := {0, (2 : ℝ) • e₀}, g := Fin.elim0, n := 1,
        f := fun _ x ↦ (x.ofLp 0 - 1) ^ 2 + x.ofLp 0 / 100 }
    let z₀ : Fin 0 → ℤ := 0; let θ₀ : EuclideanSpace ℝ (Fin 1) := 0; let lb : ℝ := -10
    let zSeq : ℕ → Fin 0 → ℤ := fun _ ↦ 0; let θSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ηSeq : ℕ → ℝ := fun t ↦ if t = 0 then (-10 : ℝ) else (-298 / 100 : ℝ)
    AssConvexity P ∧ AssCompact P ∧ AssRandom P 0 0 ∧ AssRandomRepaired P 0 0 ∧
      (∃ zStar θStar, IsOptimalSolution P zStar θStar) ∧
      (∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) ∧
      (∀ S, IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq) ∧
      (∀ S zSeq' θSeq' ηSeq',
        IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq' θSeq' ηSeq' →
        ∀ t : ℕ, ¬ IsTerminationStep P S zSeq' θSeq' ηSeq' t) := by
  intro e₀ P z₀ θ₀ lb zSeq θSeq ηSeq
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hc₀ : ∀ z : Fin 0 → ℤ, (joinState z (0 : EuclideanSpace ℝ (Fin 1))).ofLp 0 = 0 := fun z ↦ by
    simpa using joinState_natAdd z (0 : EuclideanSpace ℝ (Fin 1)) 0
  have hc₂ : ∀ z : Fin 0 → ℤ, (joinState z ((2 : ℝ) • e₀)).ofLp 0 = 2 := fun z ↦ by
    simpa [he₀_0] using joinState_natAdd z ((2 : ℝ) • e₀) 0
  have hgrad : ∀ (S : Finset (Fin 1)) (x : EuclideanSpace ℝ (Fin (0 + 1))),
      HasGradientAt (P.f S) ((2 * (x.ofLp 0 - 1) + 1 / 100) • e₀) x := fun S x ↦ by
    dsimp [P]; simpa [e₀, mul_one, pow_one, one_div] using hasGradientAt_comp_coord (d := 1) 0
      ((((hasDerivAt_id _).sub_const (1 : ℝ)).pow 2).add ((hasDerivAt_id _).div_const 100))
      (x := x)
  have hconv : AssConvexity P := by
    rw [assConvexity_iff]
    exact ⟨fun x ↦ (hgrad Finset.univ x).hasFDerivAt.differentiableAt,
      ConvexOn.add (by dsimp [P]; simpa only [one_mul, ← sub_eq_add_neg] using
          convexOn_quad_coord (d := 1) 0 1 (-1))
        (by dsimp [P]; simpa only [div_eq_inv_mul, add_zero] using
          convexOn_linear_coord (d := 1) 0 (100⁻¹) 0),
      fun j ↦ Fin.elim0 j⟩
  have hrand := assRandom_zero_of_const_f P le_rfl (fun _ ↦ rfl)
  have hf_0 : ∀ S (z : Fin 0 → ℤ), P.f S (joinState z 0) = 1 := fun S z ↦ by
    simp only [P, hc₀ z]; norm_num
  have hf_2 : ∀ S (z : Fin 0 → ℤ), P.f S (joinState z ((2 : ℝ) • e₀)) = 51 / 50 := fun S z ↦ by
    simp only [P, hc₂ z]; norm_num
  have hmemZ : ∀ z : Fin 0 → ℤ, z ∈ P.Z := fun z ↦ by
    dsimp [P]; exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  have hcut_0_2 : ∀ (S : Finset (Fin 1)) (z z' : Fin 0 → ℤ),
      objCut P S z 0 z' ((2 : ℝ) • e₀) = -298 / 100 := fun S z z' ↦ by
    rw [objCut_def, (hgrad S _).gradient, hf_0, real_inner_smul_left, inner_basis_eucl,
      PiLp.sub_apply, hc₀ z, hc₂ z']; norm_num
  have hcut_0_0 : ∀ (S : Finset (Fin 1)) (z z' : Fin 0 → ℤ),
      objCut P S z 0 z' 0 = 1 := fun S z z' ↦ by
    have hz_eq : z' = z := Subsingleton.elim _ _; subst hz_eq; rw [objCut_self, hf_0]
  have hopt : IsOptimalSolution P z₀ 0 := by
    rw [isOptimalSolution_iff, isFeasible_iff]
    refine ⟨⟨hmemZ z₀, Set.mem_insert _ _, fun j ↦ Fin.elim0 j⟩, fun z θ hzθ ↦ ?_⟩
    rw [isFeasible_iff] at hzθ; rw [hf_0]
    rcases hzθ.2.1 with rfl | rfl <;> [rw [hf_0]; (rw [hf_2]; norm_num)]
  have hlb_le : ∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ) := fun z θ hz ↦ by
    rw [isFeasible_iff] at hz
    rcases hz.2.1 with rfl | rfl <;> [rw [hf_0]; rw [hf_2]] <;> norm_num [lb]
  have hexec_exp : ∀ S, IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq := fun S ↦ by
    rw [isStochasticCuttingPlaneExec_iff]
    refine ⟨rfl, rfl, rfl, fun t _ ↦ ?_⟩
    rw [isMasterOpt_iff, isNLPOpt_iff, isFeasible_iff]
    refine ⟨⟨⟨(2 : ℝ) • e₀, (isMasterFeasible_iff).mpr ⟨hmemZ _,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), by norm_num [lb, ηSeq], fun i _ ↦ ?_,
      fun _ _ j ↦ Fin.elim0 j⟩⟩, fun _ _ _ hm ↦ ?_⟩,
      ⟨⟨hmemZ _, Set.mem_insert _ _, fun j ↦ Fin.elim0 j⟩, fun θ' hθ' ↦ ?_⟩⟩
    · simp only [zSeq, θSeq, ηSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        hcut_0_2]; exact le_rfl
    · rw [isMasterFeasible_iff] at hm
      simp only [ηSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      have hi0 := hm.2.2.2.1 0 (Nat.succ_pos t); simp only [zSeq, θSeq] at hi0
      rcases hm.2.1 with rfl | rfl
      · rw [hcut_0_0] at hi0; linarith
      · rw [hcut_0_2] at hi0; exact hi0
    · rw [isFeasible_iff] at hθ'; simp only [zSeq, θSeq]; rw [hf_0]
      rcases hθ'.2.1 with rfl | rfl <;> [rw [hf_0]; (rw [hf_2]; norm_num)]
  have hnever : ∀ S zSeq' θSeq' ηSeq',
      IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq' θSeq' ηSeq' →
      ∀ t : ℕ, ¬ IsTerminationStep P S zSeq' θSeq' ηSeq' t := fun S zSeq' θSeq' ηSeq' hexec ↦
    fin0_never_terminates P lb (-298 / 100) S zSeq' θSeq' ηSeq' hexec
      (by rw [hf_0]; norm_num [lb])
      (fun _ z θ _ hnlp ↦ by
        rw [isNLPOpt_iff, isFeasible_iff] at hnlp
        rcases hnlp.1.2.1 with h0 | h2
        · exact h0
        · exfalso; have hle := hnlp.2 0 ((isFeasible_iff).mpr
            ⟨hmemZ z, Set.mem_insert _ _, fun j ↦ Fin.elim0 j⟩)
          rw [h2, hf_2, hf_0] at hle; norm_num at hle)
      (fun _ hθ_eq ↦ ⟨0, (2 : ℝ) • e₀, (isMasterFeasible_iff).mpr ⟨hmemZ 0,
        Set.mem_insert_of_mem _ (Set.mem_singleton _), by norm_num [lb],
        fun i hi ↦ by rw [hθ_eq i hi, hcut_0_2], fun _ _ j ↦ Fin.elim0 j⟩⟩)
      (fun _ ↦ by rw [hf_0]; norm_num)
  exact ⟨hconv, by rw [assCompact_iff]; exact isCompact_singleton.union isCompact_singleton, hrand,
    hrand.to_assRandomRepaired le_rfl le_rfl, ⟨z₀, 0, hopt⟩, hlb_le, hexec_exp, hnever⟩

/-- **Refutation of `theo:convergence` under convex compact `Θ` without constraint qualification**:
for `p₁ = 0, p₂ = 1, N = 1, m = 1`, convex compact `Θ = [-1, 1]`, `g 0 x = (x 0)^2`,
`f _ x = x 0 + 1`, `lb = 0`, and `θ₀ = 0`, all standing assumptions hold, an explicit valid
execution trace exists, and every valid execution trace fails to terminate at every step `t`. -/
theorem not_theo_convergence_no_cq :
    let P : DataDrivenMINLO 0 1 1 1 :=
      { Z := {0}, Theta := {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1},
        f := fun _ x ↦ x.ofLp 0 + 1, g := fun _ x ↦ (x.ofLp 0) ^ 2, n := 1 }
    let z₀ : Fin 0 → ℤ := 0; let θ₀ : EuclideanSpace ℝ (Fin 1) := 0; let lb : ℝ := 0
    let zSeq : ℕ → Fin 0 → ℤ := fun _ ↦ 0; let θSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ηSeq : ℕ → ℝ := fun _ ↦ 0
    AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
      AssRandom P 0 0 ∧ AssRandomRepaired P 0 0 ∧
      IsOptimalSolution P 0 0 ∧
      (∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) ∧
      (∀ S, IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq) ∧
      (∀ S zSeq' θSeq' ηSeq',
        IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq' θSeq' ηSeq' →
        ∀ t : ℕ, ¬ IsTerminationStep P S zSeq' θSeq' ηSeq' t) := by
  intro P z₀ θ₀ lb zSeq θSeq ηSeq
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hf_grad : ∀ (S : Finset (Fin 1)) (x : EuclideanSpace ℝ (Fin (0 + 1))),
      HasGradientAt (P.f S) e₀ x := fun _ x ↦ by
    dsimp [P]; simpa [e₀] using hasGradientAt_comp_coord (d := 1) 0 ((hasDerivAt_id _).add_const 1)
      (x := x)
  have hg_grad : ∀ x : EuclideanSpace ℝ (Fin (0 + 1)),
      HasGradientAt (P.g 0) ((2 * x.ofLp 0) • e₀) x := fun x ↦ by
    dsimp [P]; simpa [e₀, mul_one, pow_one] using
      hasGradientAt_comp_coord (d := 1) 0 ((hasDerivAt_id _).pow 2) (x := x)
  have hconv : AssConvexity P := by
    rw [assConvexity_iff]
    refine ⟨fun x ↦ (hf_grad Finset.univ x).hasFDerivAt.differentiableAt,
      by dsimp [P]; simpa only [one_mul] using convexOn_linear_coord (d := 1) 0 1 1,
      fun j ↦ ⟨fun x ↦ by fin_cases j; exact (hg_grad x).hasFDerivAt.differentiableAt,
        by fin_cases j; dsimp [P]; simpa only [one_mul, add_zero] using
          convexOn_quad_coord (d := 1) 0 1 0⟩⟩
  have hrand := assRandom_zero_of_const_f P le_rfl (fun _ ↦ rfl)
  have hmemZ : ∀ z : Fin 0 → ℤ, z ∈ P.Z := fun z ↦ by
    dsimp [P]; exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  have hcoord : ∀ (z : Fin 0 → ℤ) (θ : EuclideanSpace ℝ (Fin 1)),
      (joinState z θ).ofLp 0 = θ.ofLp 0 := fun z θ ↦ by simpa using joinState_natAdd z θ 0
  have hfeas_eq_zero : ∀ z θ, IsFeasible P z θ → θ = 0 := fun z θ hz ↦ by
    rw [isFeasible_iff] at hz
    have hg0 := hz.2.2 0; simp only [P, hcoord z θ] at hg0
    have hθ0 : θ.ofLp 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hg0 (sq_nonneg _))
    ext i; fin_cases i; exact hθ0
  have hfeas0 : IsFeasible P 0 0 := by
    rw [isFeasible_iff]
    refine ⟨hmemZ 0, by simp only [P, Set.mem_ofPred_eq, PiLp.zero_apply, Set.mem_Icc]; norm_num,
      fun j ↦ by fin_cases j; simp [P, hcoord]⟩
  have hf_0 : ∀ S (z : Fin 0 → ℤ), P.f S (joinState z 0) = 1 := fun S z ↦ by simp [P, hcoord]
  have hmfeas_neg : ∀ S (zSeq' : ℕ → Fin 0 → ℤ) (θSeq' : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ),
      (∀ i < t, θSeq' i = 0) → IsMasterFeasible P lb S zSeq' θSeq' t 0 (-e₀) 0 :=
    fun S zSeq' θSeq' t hθ_eq ↦ by
      rw [isMasterFeasible_iff]
      refine ⟨hmemZ 0, ?_, le_rfl, fun i hi ↦ ?_, fun i hi j ↦ ?_⟩
      · simp only [P, Set.mem_ofPred_eq, PiLp.neg_apply, he₀_0, Set.mem_Icc]; norm_num
      · rw [objCut_def, hθ_eq i hi, (hf_grad (S i) _).gradient, hf_0, inner_basis_eucl]
        simp [hcoord, he₀_0]
      · fin_cases j; rw [conCut_def, hθ_eq i hi, (hg_grad _).gradient]
        simp [P, hcoord]
  have hexec_exp : ∀ S, IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq θSeq ηSeq := fun S ↦ by
    rw [isStochasticCuttingPlaneExec_iff]
    refine ⟨rfl, rfl, rfl, fun t _ ↦ ?_⟩
    rw [isMasterOpt_iff, isNLPOpt_iff]
    exact ⟨⟨⟨-e₀, hmfeas_neg S zSeq θSeq (t + 1) fun _ _ ↦ rfl⟩,
      fun _ _ _ hm ↦ (isMasterFeasible_iff.mp hm).2.2.1⟩,
      ⟨hfeas0, fun θ' hθ' ↦ by rw [hfeas_eq_zero 0 θ' hθ']⟩⟩
  have hnever : ∀ S zSeq' θSeq' ηSeq',
      IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq' θSeq' ηSeq' →
      ∀ t : ℕ, ¬ IsTerminationStep P S zSeq' θSeq' ηSeq' t := fun S zSeq' θSeq' ηSeq' hexec ↦
    fin0_never_terminates P lb 0 S zSeq' θSeq' ηSeq' hexec (by rw [hf_0]; norm_num [lb])
      (fun _ _ _ _ hnlp ↦ hfeas_eq_zero _ _ (isNLPOpt_iff.mp hnlp).1)
      (fun t hθ_eq ↦ ⟨0, -e₀, hmfeas_neg S zSeq' θSeq' (t + 1) hθ_eq⟩)
      (fun _ ↦ by rw [hf_0]; norm_num)
  exact ⟨hconv, by rw [assCompact_iff]; exact isCompact_Icc_fin1 (-1) 1, convex_Icc_fin1 (-1) 1,
    hrand, hrand.to_assRandomRepaired le_rfl le_rfl,
    by rw [isOptimalSolution_iff]; exact ⟨hfeas0, fun z θ hzθ ↦ by
      rw [hfeas_eq_zero z θ hzθ, hf_0, hf_0]⟩,
    fun z θ hz ↦ by rw [hfeas_eq_zero z θ hz, hf_0]; norm_num [lb], hexec_exp, hnever⟩

end StructuralRefutations

/-! ### Section 5: `K = 2` Tail Refutations of `theo:convergence` and `lem:lower_bound` -/

section TailRefutations

private noncomputable def tailMINLO (n : ℕ) : DataDrivenMINLO 1 0 (10 * n) 0 where
  Z := {fun _ ↦ 0, fun _ ↦ 4 * (n : ℤ)}
  Theta := {0}
  f := fun S x ↦
    ((4 * (n : ℝ) - x.ofLp 0) / (4 * (n : ℝ))) ^ 2 +
      (if S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 then (n : ℝ)⁻¹ else 0) *
        (x.ofLp 0 - (x.ofLp 0) ^ 2 / (4 * (n : ℝ)))
  g := Fin.elim0
  n := n

private def tailZSeq (n : ℕ) (S : ℕ → Finset (Fin (10 * n))) (t : ℕ) : Fin 1 → ℤ :=
  if t = 0 then (fun _ ↦ 0)
  else if S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 then (fun _ ↦ 0)
  else (fun _ ↦ 4 * (n : ℤ))

private def tailEtaSeq {N : ℕ} (S : ℕ → Finset (Fin N)) (t : ℕ) : ℝ :=
  if t = 0 then 0 else if S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 then 1 else 0

private lemma tailMINLO_hasGradientAt (n : ℕ) (S : Finset (Fin (10 * n)))
    (x : EuclideanSpace ℝ (Fin (1 + 0))) :
    let cS : ℝ := if S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 then (n : ℝ)⁻¹ else 0
    HasGradientAt ((tailMINLO n).f S)
      ((2 * ((4 * (n : ℝ) - x.ofLp 0) / (4 * (n : ℝ))) * (-(4 * (n : ℝ))⁻¹) +
        cS * (1 - 2 * x.ofLp 0 / (4 * (n : ℝ)))) •
        WithLp.toLp 2 (Pi.single 0 (1 : ℝ))) x := by
  intro cS
  have hd1 : HasDerivAt (fun y : ℝ ↦ ((4 * (n : ℝ) - y) / (4 * (n : ℝ))) ^ 2)
      (2 * ((4 * (n : ℝ) - x.ofLp 0) / (4 * (n : ℝ))) * (-(4 * (n : ℝ))⁻¹)) (x.ofLp 0) := by
    have h := (((hasDerivAt_id (x.ofLp 0)).const_sub (4 * (n : ℝ))).div_const
      (4 * (n : ℝ))).fun_pow 2
    rw [show (↑(2 : ℕ) : ℝ) * ((4 * (n : ℝ) - id (x.ofLp 0)) / (4 * (n : ℝ))) ^ (2 - 1) *
        (-1 / (4 * (n : ℝ))) =
        2 * ((4 * (n : ℝ) - x.ofLp 0) / (4 * (n : ℝ))) * (-(4 * (n : ℝ))⁻¹) by
      simp only [id_eq, div_eq_inv_mul]; ring] at h
    exact h
  have hd2 : HasDerivAt (fun y : ℝ ↦ cS * (y - y ^ 2 / (4 * (n : ℝ))))
      (cS * (1 - 2 * x.ofLp 0 / (4 * (n : ℝ)))) (x.ofLp 0) := by
    have h := ((hasDerivAt_id (x.ofLp 0)).fun_sub
      (((hasDerivAt_id (x.ofLp 0)).fun_pow 2).div_const (4 * (n : ℝ)))).const_mul cS
    rw [show cS * (1 - (↑(2 : ℕ) : ℝ) * id (x.ofLp 0) ^ (2 - 1) * 1 / (4 * (n : ℝ))) = _ by
      simp only [id_eq, mul_one]; rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]] at h
    exact h
  exact hasGradientAt_comp_coord (d := 1) 0 (hd1.fun_add hd2)

private lemma tailMINLO_bundle {n : ℕ} (hn : 1 ≤ n) :
    AssConvexity (tailMINLO n) ∧ AssCompact (tailMINLO n) ∧ Convex ℝ (tailMINLO n).Theta ∧
      AssRandom (tailMINLO n) 0 1 ∧ AssRandomRepaired (tailMINLO n) 0 1 ∧
      IsOptimalSolution (tailMINLO n) (fun _ ↦ 4 * (n : ℤ)) 0 ∧
      (∀ z θ, IsFeasible (tailMINLO n) z θ →
        (0 : ℝ) ≤ (tailMINLO n).f Finset.univ (joinState z θ)) ∧
      IsFeasible (tailMINLO n) (fun _ ↦ 0) 0 ∧
      (∀ S, IsStochasticCuttingPlaneExec (tailMINLO n) (fun _ ↦ 0) 0 0 S
          (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) ∧
        ¬ IsTerminationStep (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) 0 ∧
        IsTerminationStep (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) 1) ∧
      (∀ S zSeq' θSeq' ηSeq',
        IsStochasticCuttingPlaneExec (tailMINLO n) (fun _ ↦ 0) 0 0 S zSeq' θSeq' ηSeq' →
        ¬ IsTerminationStep (tailMINLO n) S zSeq' θSeq' ηSeq' 0 ∧
          IsTerminationStep (tailMINLO n) S zSeq' θSeq' ηSeq' 1 ∧
          zSeq' 1 = tailZSeq n S 1 ∧ θSeq' 1 = 0 ∧ ηSeq' 1 = tailEtaSeq S 1) ∧
      IsProbabilityMeasure (uniformSubsetMeasure (Fin (10 * n)) n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h4n_ne : 4 * (n : ℝ) ≠ 0 := by positivity
  have hz4 : ((4 * (n : ℤ) : ℤ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have h0 : (joinState (fun _ : Fin 1 ↦ (0 : ℤ)) (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = 0 := by
    simpa using joinState_castAdd (fun _ : Fin 1 ↦ (0 : ℤ)) (0 : EuclideanSpace ℝ (Fin 0)) 0
  have h4 : (joinState (fun _ : Fin 1 ↦ 4 * (n : ℤ))
      (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = 4 * (n : ℝ) := by
    simpa [hz4] using
      joinState_castAdd (fun _ : Fin 1 ↦ 4 * (n : ℤ)) (0 : EuclideanSpace ℝ (Fin 0)) 0
  have hf0 : ∀ T, (tailMINLO n).f T (joinState (fun _ : Fin 1 ↦ (0 : ℤ)) 0) = 1 := fun T ↦ by
    simp only [tailMINLO, h0, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, add_zero]; rw [div_self h4n_ne, one_pow]
  have hf4 : ∀ T, (tailMINLO n).f T (joinState (fun _ : Fin 1 ↦ 4 * (n : ℤ)) 0) = 0 := fun T ↦ by
    simp only [tailMINLO, h4, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, show 4 * (n : ℝ) - (4 * (n : ℝ)) ^ 2 / (4 * (n : ℝ)) = 0 by field_simp; ring,
      mul_zero, add_zero]
  have hconv : AssConvexity (tailMINLO n) := by
    rw [assConvexity_iff]
    have hfu : (tailMINLO n).f Finset.univ = fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((-(4 * (n : ℝ))⁻¹) * x.ofLp 0 + 1) ^ 2 := by
      ext x; simp only [tailMINLO, ne_eq, not_true_eq_false, false_and, ite_false, zero_mul,
        add_zero]; congr 1; field_simp; ring
    exact ⟨fun x ↦ (tailMINLO_hasGradientAt n Finset.univ x).hasFDerivAt.differentiableAt,
      hfu ▸ convexOn_quad_coord (d := 1) 0 (-(4 * (n : ℝ))⁻¹) 1, fun j ↦ Fin.elim0 j⟩
  have hrand : AssRandom (tailMINLO n) 0 1 := by
    let _ := isProbabilityMeasure_uniformSubsetMeasure
      (U := Fin (10 * n)) (by simpa using (by omega : n ≤ 10 * n))
    rw [assRandom_iff]; intro z hz θ _ ε hε0 _
    have hcoord : (joinState z θ).ofLp 0 = 0 ∨ (joinState z θ).ofLp 0 = 4 * (n : ℝ) := by
      simp only [tailMINLO, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · left; simpa using joinState_castAdd (fun _ : Fin 1 ↦ (0 : ℤ)) θ 0
      · right; simpa [hz4] using joinState_castAdd (fun _ : Fin 1 ↦ 4 * (n : ℤ)) θ 0
    have hx0 : (joinState z θ).ofLp 0 - (joinState z θ).ofLp 0 ^ 2 / (4 * (n : ℝ)) = 0 := by
      rcases hcoord with hc | hc <;> rw [hc] <;> [ring; (field_simp; ring)]
    have hgrad_norm : ∀ S : Finset (Fin (10 * n)),
        ‖∇ ((tailMINLO n).f S) (joinState z θ) -
          ∇ ((tailMINLO n).f Finset.univ) (joinState z θ)‖ =
          if S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 then (n : ℝ)⁻¹ else 0 := fun S ↦ by
      rw [(tailMINLO_hasGradientAt n S _).gradient,
        (tailMINLO_hasGradientAt n Finset.univ _).gradient]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_mul, add_zero, ← sub_smul,
        add_sub_cancel_left]
      have hderiv_abs : |1 - 2 * (joinState z θ).ofLp 0 / (4 * (n : ℝ))| = 1 := by
        rcases hcoord with hc | hc <;> rw [hc]
        · norm_num
        · rw [show 2 * (4 * (n : ℝ)) / (4 * (n : ℝ)) = 2 by field_simp]; norm_num
      rw [norm_smul, norm_basis_eucl, mul_one, Real.norm_eq_abs, abs_mul, hderiv_abs, mul_one]
      split_ifs <;> simp [abs_of_pos hn_pos]
    refine ⟨?_, ?_⟩
    · rw [show {S : Finset (Fin (10 * n)) | |(tailMINLO n).f S (joinState z θ) -
          (tailMINLO n).f Finset.univ (joinState z θ)| ≤ _} = Set.univ from by
        ext S; simp [tailMINLO, hx0]]
      dsimp only [tailMINLO]; rw [probReal_univ]; linarith
    · by_cases hε_lt : ε < 1 / 10
      · have hlog1 : 1 ≤ Real.log (1 / ε) := le_of_lt ((Real.lt_log_iff_exp_lt
            (one_div_pos.mpr hε0)).mpr (Real.exp_one_lt_d9.trans
            (by linarith [(lt_div_iff₀ hε0).mpr (by linarith : 10 * ε < 1)])))
        have hinv_le : (n : ℝ)⁻¹ ≤
            1 * Real.sqrt ((((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) * Real.log (1 / ε) /
              ((tailMINLO n).n : ℝ)) := by
          simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_mul, tailMINLO]
          refine Real.le_sqrt_of_sq_le ((?_ : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹).trans ?_)
          · rw [sq, mul_inv_le_iff₀ hn_pos, inv_mul_cancel₀ hn_pos.ne']
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
          · rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hlog1 hn_pos.le
        rw [show {S : Finset (Fin (10 * n)) | ‖∇ ((tailMINLO n).f S) (joinState z θ) -
            ∇ ((tailMINLO n).f Finset.univ) (joinState z θ)‖ ≤ _} = Set.univ from by
          ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hgrad_norm]
          split_ifs <;> [exact hinv_le; positivity]]
        dsimp only [tailMINLO]; rw [probReal_univ]; linarith
      · change 1 - ε ≤ (uniformSubsetMeasure (Fin (10 * n)) n).real
          {S | ‖∇ ((tailMINLO n).f S) (joinState z θ) -
              ∇ ((tailMINLO n).f Finset.univ) (joinState z θ)‖ ≤
            1 * Real.sqrt ((((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) * Real.log (1 / ε) / (n : ℝ))}
        refine le_trans ?_ (measureReal_mono
          (s₁ := {S : Finset (Fin (10 * n)) | ¬ ∃ i ∈ S, i.val = 0})
          (fun S hS ↦ ?_) (measure_ne_top _ _))
        · rw [uniformSubsetMeasure_not_val0_eq hn]; linarith [not_lt.mp hε_lt]
        · simp only [Set.mem_ofPred_eq] at hS ⊢
          rw [hgrad_norm, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hS]; positivity
  have hf_nn : ∀ z θ, (0 : ℝ) ≤ (tailMINLO n).f Finset.univ (joinState z θ) := fun z θ ↦ by
    simp only [tailMINLO, ne_eq, not_true_eq_false, false_and, ite_false, zero_mul, add_zero]
    exact sq_nonneg _
  have hfeas0 : IsFeasible (tailMINLO n) (fun _ ↦ 0) 0 := by
    rw [isFeasible_iff]
    exact ⟨by simp [tailMINLO], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩
  have hopt : IsOptimalSolution (tailMINLO n) (fun _ ↦ 4 * (n : ℤ)) 0 := by
    rw [isOptimalSolution_iff, isFeasible_iff]
    exact ⟨⟨by simp [tailMINLO], Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩,
      fun z θ _ ↦ (hf4 Finset.univ).symm ▸ hf_nn z θ⟩
  have hcut : ∀ (S : Finset (Fin (10 * n))) (z' : Fin 1 → ℤ),
      objCut (tailMINLO n) S (fun _ ↦ 0) 0 z' 0 = 1 + (-(2 * (n : ℝ))⁻¹ +
        if S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 then (n : ℝ)⁻¹ else 0) * (z' 0 : ℝ) := fun S z' ↦ by
    have hz' : (joinState z' (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = (z' 0 : ℝ) := by
      simpa using joinState_castAdd z' (0 : EuclideanSpace ℝ (Fin 0)) 0
    rw [objCut_def, (tailMINLO_hasGradientAt n S _).gradient, real_inner_smul_left,
      inner_basis_eucl, hf0 S, PiLp.sub_apply, h0, hz']
    simp only [sub_zero]; congr 1; congr 1; field_simp; ring
  have hmfeas_step0 : ∀ (S : ℕ → Finset (Fin (10 * n))) (zS : ℕ → Fin 1 → ℤ)
      (θS : ℕ → EuclideanSpace ℝ (Fin 0)), zS 0 = (fun _ ↦ 0) →
      IsMasterFeasible (tailMINLO n) 0 S zS θS 1 (tailZSeq n S 1) 0 (tailEtaSeq S 1) := by
    intro S zS θS hz0
    rw [isMasterFeasible_iff]
    refine ⟨by simp only [tailZSeq, one_ne_zero, ite_false]; split_ifs <;> simp [tailMINLO],
      Set.mem_singleton 0,
      by simp only [tailEtaSeq, one_ne_zero, ite_false]; split_ifs <;> norm_num,
      fun i hi ↦ ?_, fun _ _ j ↦ Fin.elim0 j⟩
    obtain rfl := Nat.lt_one_iff.mp hi
    rw [hz0, Subsingleton.elim (θS 0) 0]
    simp only [tailZSeq, tailEtaSeq, one_ne_zero, ite_false]
    split_ifs with hcond
    · rw [hcut (S 0) (fun _ ↦ 0)]; simp
    · rw [hcut (S 0) (fun _ ↦ 4 * (n : ℤ)), ite_eq_right_iff.mpr fun h ↦ absurd h hcond, hz4,
        add_zero, show -(2 * (n : ℝ))⁻¹ * (4 * (n : ℝ)) = -2 by field_simp; ring]; norm_num
  have hexec : ∀ S, IsStochasticCuttingPlaneExec (tailMINLO n) (fun _ ↦ 0) 0 0 S
      (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) ∧
      ¬ IsTerminationStep (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) 0 ∧
      IsTerminationStep (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) 1 := fun S ↦ by
    have hnot0 :
        ¬ IsTerminationStep (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) 0 := by
      rw [isTerminationStep_iff]; rintro ⟨hle, _⟩
      simp only [tailZSeq, tailEtaSeq, ite_true, hf0] at hle; norm_num at hle
    have hterm1 :
        IsTerminationStep (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) (tailEtaSeq S) 1 := by
      rw [isTerminationStep_iff]; refine ⟨?_, fun j ↦ Fin.elim0 j⟩
      simp only [tailZSeq, tailEtaSeq, one_ne_zero, ite_false]; split_ifs <;> simp [hf0, hf4]
    refine ⟨?_, hnot0, hterm1⟩
    rw [isStochasticCuttingPlaneExec_iff]
    refine ⟨rfl, rfl, rfl, fun t ht ↦ ?_⟩
    cases t with
    | zero =>
      rw [isMasterOpt_iff, isNLPOpt_iff, isFeasible_iff]
      refine ⟨⟨⟨0, hmfeas_step0 S _ _ rfl⟩, fun z' θ' η' hm ↦ ?_⟩,
        ⟨⟨by simp only [tailZSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
             split_ifs <;> simp [tailMINLO],
          Set.mem_singleton 0, fun j ↦ Fin.elim0 j⟩, fun θ' _ ↦ by rw [Subsingleton.elim θ' 0]⟩⟩
      rw [isMasterFeasible_iff] at hm
      simp only [tailEtaSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      split_ifs with hcond
      · have hi0 := hm.2.2.2.1 0 (Nat.succ_pos 0); simp only [tailZSeq, ite_true] at hi0
        rw [Subsingleton.elim θ' 0, hcut (S 0) z',
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hi0
        have hz' := hm.1; simp only [tailMINLO, Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · simp only [Int.cast_zero, mul_zero, add_zero] at hi0; exact hi0
        · rw [hz4, show (-(2 * (n : ℝ))⁻¹ + (n : ℝ)⁻¹) * (4 * (n : ℝ)) = 2 by
            field_simp; ring] at hi0; linarith
      · exact hm.2.2.1
    | succ t' => exact absurd hterm1 (ht 1 (Nat.succ_le_succ (Nat.zero_le t')))
  have huniq : ∀ S zSeq' θSeq' ηSeq',
      IsStochasticCuttingPlaneExec (tailMINLO n) (fun _ ↦ 0) 0 0 S zSeq' θSeq' ηSeq' →
      ¬ IsTerminationStep (tailMINLO n) S zSeq' θSeq' ηSeq' 0 ∧
        IsTerminationStep (tailMINLO n) S zSeq' θSeq' ηSeq' 1 ∧
        zSeq' 1 = tailZSeq n S 1 ∧ θSeq' 1 = 0 ∧ ηSeq' 1 = tailEtaSeq S 1 := by
    intro S zSeq' θSeq' ηSeq' hx
    obtain ⟨hz0, hθ0, hη0, hstep⟩ := isStochasticCuttingPlaneExec_iff.mp hx
    have hnot0' : ¬ IsTerminationStep (tailMINLO n) S zSeq' θSeq' ηSeq' 0 := by
      rw [isTerminationStep_iff, hz0, hθ0, hη0, hf0]; rintro ⟨hle, _⟩; norm_num at hle
    obtain ⟨hmaster, _⟩ := hstep 0 fun s hs ↦ by rw [Nat.le_zero.mp hs]; exact hnot0'
    obtain ⟨⟨θM, hm⟩, hmin⟩ := isMasterOpt_iff.mp hmaster
    rw [isMasterFeasible_iff] at hm
    have hθ1 : θSeq' 1 = 0 := Subsingleton.elim _ _
    have hi0 := hm.2.2.2.1 0 (Nat.succ_pos 0)
    rw [hz0, hθ0, Subsingleton.elim θM 0, hcut (S 0) (zSeq' 1)] at hi0
    have hz1_mem := hm.1; simp only [tailMINLO, Finset.mem_insert, Finset.mem_singleton] at hz1_mem
    have hle := hmin _ _ _ (hmfeas_step0 S zSeq' θSeq' hz0)
    have hz1_eq : zSeq' 1 = tailZSeq n S 1 ∧ ηSeq' 1 = tailEtaSeq S 1 := by
      by_cases hcond : S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0
      · simp only [tailZSeq, tailEtaSeq, one_ne_zero, ite_false] at hle ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hle
        rcases hz1_mem with hz1_0 | hz1_4
        · rw [hz1_0] at hi0; simp only [Int.cast_zero, mul_zero, add_zero] at hi0
          refine ⟨?_, ?_⟩ <;> rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          · exact hz1_0
          · exact le_antisymm hle hi0
        · rw [hz1_4, hz4, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
            show (-(2 * (n : ℝ))⁻¹ + (n : ℝ)⁻¹) * (4 * (n : ℝ)) = 2 by field_simp; ring] at hi0
          exact absurd hle (by linarith)
      · simp only [tailZSeq, tailEtaSeq, one_ne_zero, ite_false] at hle ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hle
        rcases hz1_mem with hz1_0 | hz1_4
        · rw [hz1_0] at hi0; simp only [Int.cast_zero, mul_zero, add_zero] at hi0
          exact absurd hle (by linarith)
        · refine ⟨?_, ?_⟩ <;> rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
          · exact hz1_4
          · exact le_antisymm hle hm.2.2.1
    have hterm1' : IsTerminationStep (tailMINLO n) S zSeq' θSeq' ηSeq' 1 := by
      have ht1 := (hexec S).2.2
      rw [isTerminationStep_iff] at ht1 ⊢; rw [hz1_eq.1, hθ1, hz1_eq.2]; exact ht1
    exact ⟨hnot0', hterm1', hz1_eq.1, hθ1, hz1_eq.2⟩
  exact ⟨hconv, by rw [assCompact_iff]; exact isCompact_singleton, convex_singleton 0, hrand,
    hrand.to_assRandomRepaired (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1), hopt,
    fun z θ _ ↦ hf_nn z θ, hfeas0, hexec, huniq,
    isProbabilityMeasure_uniformSubsetMeasure
      (U := Fin (10 * n)) (by simpa using (by omega : n ≤ 10 * n))⟩

private lemma tailMINLO_gap_sets {n : ℕ} (hn : 1 ≤ n) (S : ℕ → Finset (Fin (10 * n)))
    (hS₀ : S 0 ∈ (Finset.univ : Finset (Fin (10 * n))).powersetCard n) :
    let zStar : Fin 1 → ℤ := fun _ ↦ 4 * (n : ℤ)
    ((tailMINLO n).f Finset.univ (joinState (tailZSeq n S 1) 0) -
        (tailMINLO n).f Finset.univ (joinState zStar 0) =
      if ∃ i ∈ S 0, i.val = 0 then 1 else 0) ∧
    (etaStar (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) 2 (Nat.succ_pos 1) zStar 0 -
        (tailMINLO n).f Finset.univ (joinState zStar 0) =
      if ∃ i ∈ S 0, i.val = 0 then 3 else 0) := by
  intro zStar
  have hne_univ : S 0 ≠ Finset.univ := fun hEq ↦ by
    have hc := (Finset.mem_powersetCard.mp hS₀).2
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz4 : ((4 * (n : ℤ) : ℤ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have h0 : (joinState (fun _ : Fin 1 ↦ (0 : ℤ)) (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = 0 := by
    simpa using joinState_castAdd (fun _ : Fin 1 ↦ (0 : ℤ)) (0 : EuclideanSpace ℝ (Fin 0)) 0
  have h4 : (joinState zStar (0 : EuclideanSpace ℝ (Fin 0))).ofLp 0 = 4 * (n : ℝ) := by
    simpa [zStar, hz4] using joinState_castAdd zStar (0 : EuclideanSpace ℝ (Fin 0)) 0
  have hf_star : (tailMINLO n).f Finset.univ (joinState zStar 0) = 0 := by simp [tailMINLO, h4]
  have hf_zero : (tailMINLO n).f Finset.univ (joinState (fun _ : Fin 1 ↦ (0 : ℤ)) 0) = 1 := by
    simp only [tailMINLO, h0, sub_zero, ne_eq, not_true_eq_false, false_and, ite_false, zero_mul,
      add_zero]; rw [div_self (by positivity), one_pow]
  have hcut_at0 : ∀ T, objCut (tailMINLO n) T (fun _ ↦ 0) 0 zStar 0 = 1 + (-(2 * (n : ℝ))⁻¹ +
      if T ≠ Finset.univ ∧ ∃ i ∈ T, i.val = 0 then (n : ℝ)⁻¹ else 0) * (4 * (n : ℝ)) := fun T ↦ by
    rw [objCut_def, (tailMINLO_hasGradientAt n T _).gradient, real_inner_smul_left,
      inner_basis_eucl, PiLp.sub_apply, h0, h4]
    have hfT0 : (tailMINLO n).f T (joinState (fun _ : Fin 1 ↦ (0 : ℤ)) 0) = 1 := by
      simp only [tailMINLO, h0, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, add_zero]; rw [div_self (by positivity), one_pow]
    rw [hfT0]; simp only [sub_zero]; congr 1; congr 1; field_simp; ring
  rw [hf_star, sub_zero, sub_zero]
  by_cases h0_mem : ∃ i ∈ S 0, i.val = 0
  · have hcond : S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 := ⟨hne_univ, h0_mem⟩
    have hcut0 : objCut (tailMINLO n) (S 0) (tailZSeq n S 0) 0 zStar 0 = 3 := by
      simp only [tailZSeq, ite_true, hcut_at0 (S 0)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; field_simp; ring
    have hcut1 : objCut (tailMINLO n) (S 1) (tailZSeq n S 1) 0 zStar 0 ≤ 3 := by
      simp only [tailZSeq, one_ne_zero, ite_false]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hcut_at0 (S 1)]
      split_ifs
      · rw [show 1 + (-(2 * (n : ℝ))⁻¹ + (n : ℝ)⁻¹) * (4 * (n : ℝ)) = 3 by field_simp; ring]
      · rw [show 1 + (-(2 * (n : ℝ))⁻¹ + 0) * (4 * (n : ℝ)) = -1 by field_simp; ring]; norm_num
    have heta_ge := objCut_le_etaStar (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0)
      (Nat.succ_pos 1) (i := 0) (by norm_num) zStar 0
    have heta_le : etaStar (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) 2
        (Nat.succ_pos 1) zStar 0 ≤ 3 := etaStar_le_of_forall _ _ _ _ _ fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hcut0.le; exact hcut1]
    simp [h0_mem, tailZSeq, hcond, hf_zero, le_antisymm heta_le (hcut0 ▸ heta_ge)]
  · have hcond : ¬ (S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0) := fun h ↦ h0_mem h.2
    have hcut0 : objCut (tailMINLO n) (S 0) (tailZSeq n S 0) 0 zStar 0 = -1 := by
      simp only [tailZSeq, ite_true, hcut_at0 (S 0), hcond, ite_false, add_zero]; field_simp; ring
    have hcut1 : objCut (tailMINLO n) (S 1) (tailZSeq n S 1) 0 zStar 0 = 0 := by
      simp only [tailZSeq, one_ne_zero, ite_false, hcond]
      change objCut (tailMINLO n) (S 1) zStar 0 zStar 0 = 0
      rw [objCut_self]; simp [tailMINLO, h4,
        show 4 * (n : ℝ) - (4 * (n : ℝ)) ^ 2 / (4 * (n : ℝ)) = 0 by field_simp; ring]
    have heta_ge := objCut_le_etaStar (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0)
      (Nat.succ_pos 1) (i := 1) (by norm_num) zStar 0
    have heta_le : etaStar (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) 2
        (Nat.succ_pos 1) zStar 0 ≤ 0 := etaStar_le_of_forall _ _ _ _ _ fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> linarith
    refine ⟨?_, ?_⟩
    · simp only [tailZSeq, one_ne_zero, ite_false]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0_mem]; exact hf_star
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_mem]
      exact le_antisymm heta_le (hcut1 ▸ heta_ge)

private lemma tailMINLO_prob_of_event_iff {n : ℕ} (hn : 1 ≤ n)
    (E : (ℕ → Finset (Fin (10 * n))) → Prop)
    (hE : ∀ S : ℕ → Finset (Fin (10 * n)),
      S 0 ∈ (Finset.univ : Finset (Fin (10 * n))).powersetCard n →
      (E S ↔ ¬ ∃ i ∈ S 0, i.val = 0)) :
    (∀ S_rest : ℕ → Finset (Fin (10 * n)),
      (uniformSubsetMeasure (Fin (10 * n)) n).real
        {S₀ | E (fun t ↦ if t = 0 then S₀ else S_rest t)} = 9 / 10) ∧
    ((uniformSubsetMeasure (Fin (10 * n)) n).prod
        (uniformSubsetMeasure (Fin (10 * n)) n)).real
      {p | E (fun t ↦ if t = 0 then p.1 else p.2)} = 9 / 10 := by
  let μ := uniformSubsetMeasure (Fin (10 * n)) n
  let _ := isProbabilityMeasure_uniformSubsetMeasure
    (U := Fin (10 * n)) (by simpa using (by omega : n ≤ 10 * n))
  let Pset : Set (Finset (Fin (10 * n))) :=
    ((Finset.univ : Finset (Fin (10 * n))).powersetCard n : Set (Finset (Fin (10 * n))))
  let A : Set (Finset (Fin (10 * n))) := {S₀ | ¬ ∃ i ∈ S₀, i.val = 0} ∩ Pset
  refine ⟨fun S_rest ↦ (measureReal_uniformSubsetMeasure_congr ?_).trans
      (uniformSubsetMeasure_not_val0_eq hn), ?_⟩
  · ext S₀; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun ⟨h, hS₀⟩ ↦ ⟨(hE _ (by simpa using hS₀)).mp h, hS₀⟩,
      fun ⟨h0, hS₀⟩ ↦ ⟨(hE _ (by simpa using hS₀)).mpr h0, hS₀⟩⟩
  · have hμ_P : μ Pset = 1 := by
      dsimp only [μ, Pset]; rw [uniformSubsetMeasure_def]
      refine uniformOn_self ((Finset.univ : Finset (Fin (10 * n))).powersetCard n).finite_toSet
        (Finset.coe_nonempty.mpr (Finset.card_pos.mp ?_))
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    have hinter_eq : {p : Finset (Fin (10 * n)) × Finset (Fin (10 * n)) |
        E (fun t ↦ if t = 0 then p.1 else p.2)} ∩ (Pset ×ˢ Pset) = A ×ˢ Pset := by
      ext ⟨S₀, S₁⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, A, Pset, Finset.mem_coe]
      exact ⟨fun ⟨hmem, hS₀, hS₁⟩ ↦ ⟨⟨(hE _ (by simpa using hS₀)).mp hmem, hS₀⟩, hS₁⟩,
        fun ⟨⟨h0, hS₀⟩, hS₁⟩ ↦ ⟨(hE _ (by simpa using hS₀)).mpr h0, hS₀, hS₁⟩⟩
    have hcomp : (μ.prod μ) (Pset ×ˢ Pset)ᶜ = 0 := by
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
        Measure.prod_prod, hμ_P, mul_one]; norm_num
    have hnull : (μ.prod μ) ({p : Finset (Fin (10 * n)) × Finset (Fin (10 * n)) |
        E (fun t ↦ if t = 0 then p.1 else p.2)} \ (Pset ×ˢ Pset)) = 0 :=
      measure_mono_null (fun _ hp ↦ hp.2) hcomp
    have hμ_E : (μ.prod μ) {p | E (fun t ↦ if t = 0 then p.1 else p.2)} =
        (μ.prod μ) ({p | E (fun t ↦ if t = 0 then p.1 else p.2)} ∩ (Pset ×ˢ Pset)) :=
      (measure_inter_add_sdiff _ (MeasurableSet.of_discrete (s := Pset ×ˢ Pset))).symm.trans
        (by rw [hnull, add_zero])
    change (μ.prod μ).real _ = 9 / 10
    rw [Measure.real_def, hμ_E, hinter_eq, Measure.prod_prod, ENNReal.toReal_mul, hμ_P,
      ENNReal.toReal_one, mul_one, ← Measure.real_def]
    exact (measureReal_uniformSubsetMeasure_congr (by simp [A, Pset])).trans
      (uniformSubsetMeasure_not_val0_eq hn)

private lemma exists_nat_mul_exp_lt {C M : ℝ} (hC : 0 < C) :
    ∃ n : ℕ, 1 ≤ n ∧ M * Real.exp (-(n : ℝ) / C) < 1 / 10 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (10 * M * C))
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn).le
  have hexp_gt : 10 * M < Real.exp ((n : ℝ) / C) := by
    have h1 : 10 * M < (n : ℝ) / C := (lt_div_iff₀ hC).mpr ((le_max_right _ _).trans_lt hn)
    linarith [Real.add_one_le_exp ((n : ℝ) / C)]
  refine ⟨n, hn1, ?_⟩
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith

/-- **Optimality-gap tail refutation of `theo:convergence`**: for every constant `J > 0`, there
exists `n ≥ 1` (`N = 10 * n`, `p₁ = 1, p₂ = 0, m = 0`) such that the explicit instance
`tailMINLO n` satisfies `AssConvexity`, `AssCompact`, `Convex ℝ P.Theta`, `AssRandom P 0 1`,
`AssRandomRepaired P 0 1`, optimal solution existence, `0 ≤ f`, and valid Algorithm 2 execution
stopping at `K = 2` (`T = 1`) for every `S`, yet `f(z_1; [N]) - f(z*; [N]) ≤ 1 / 2` has exact
probability `9 / 10`, strictly smaller than
`1 - (2K + 1) * exp (-n * (1/2)^2 / ((2 + √(p₁ + p₂))^2 * J))`. -/
theorem not_theo_convergence_optimality_tail (J : ℝ) (hJ : 0 < J) :
    ∃ n : ℕ, 1 ≤ n ∧
      let N : ℕ := 10 * n
      let P : DataDrivenMINLO 1 0 N 0 :=
        { Z := {fun _ ↦ (0 : ℤ), fun _ ↦ 4 * (n : ℤ)}, g := Fin.elim0, n := n,
          Theta := {(0 : EuclideanSpace ℝ (Fin 0))},
          f := fun S x ↦ ((4 * (n : ℝ) - x.ofLp 0) / (4 * (n : ℝ))) ^ 2 +
            (if S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 then (n : ℝ)⁻¹ else 0) *
              (x.ofLp 0 - (x.ofLp 0) ^ 2 / (4 * (n : ℝ))) }
      let z₀ : Fin 1 → ℤ := fun _ ↦ 0; let θ₀ : EuclideanSpace ℝ (Fin 0) := 0; let lb : ℝ := 0
      let zStar : Fin 1 → ℤ := fun _ ↦ 4 * (n : ℤ); let θStar : EuclideanSpace ℝ (Fin 0) := 0
      let zSeq : (ℕ → Finset (Fin N)) → ℕ → Fin 1 → ℤ := fun S t ↦
        if t = 0 then z₀ else if S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 then z₀ else zStar
      let θSeq : (ℕ → Finset (Fin N)) → ℕ → EuclideanSpace ℝ (Fin 0) := fun _ _ ↦ 0
      let ηSeq : (ℕ → Finset (Fin N)) → ℕ → ℝ := fun S t ↦
        if t = 0 then 0 else if S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 then 1 else 0
      AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
        AssRandom P 0 1 ∧ AssRandomRepaired P 0 1 ∧
        IsOptimalSolution P zStar θStar ∧
        (∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) ∧
        IsFeasible P z₀ θ₀ ∧
        (∀ S, IsStochasticCuttingPlaneExec P z₀ θ₀ lb S (zSeq S) (θSeq S) (ηSeq S) ∧
          ¬ IsTerminationStep P S (zSeq S) (θSeq S) (ηSeq S) 0 ∧
          IsTerminationStep P S (zSeq S) (θSeq S) (ηSeq S) 1) ∧
        (∀ S zSeq' θSeq' ηSeq',
          IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq' θSeq' ηSeq' →
          ¬ IsTerminationStep P S zSeq' θSeq' ηSeq' 0 ∧
            IsTerminationStep P S zSeq' θSeq' ηSeq' 1 ∧
            zSeq' 1 = zSeq S 1 ∧ θSeq' 1 = 0 ∧ ηSeq' 1 = ηSeq S 1) ∧
        IsProbabilityMeasure (uniformSubsetMeasure (Fin N) n) ∧
        (∀ S_rest : ℕ → Finset (Fin N),
          let mkS := fun (S₀ : Finset (Fin N)) (t : ℕ) ↦ if t = 0 then S₀ else S_rest t
          (uniformSubsetMeasure (Fin N) n).real
            {S₀ | P.f Finset.univ (joinState (zSeq (mkS S₀) 1) (θSeq (mkS S₀) 1)) -
              P.f Finset.univ (joinState zStar θStar) ≤ 1 / 2} = 9 / 10) ∧
        ((uniformSubsetMeasure (Fin N) n).prod (uniformSubsetMeasure (Fin N) n)).real
          {p | let S := fun t : ℕ ↦ if t = 0 then p.1 else p.2
            P.f Finset.univ (joinState (zSeq S 1) (θSeq S 1)) -
              P.f Finset.univ (joinState zStar θStar) ≤ 1 / 2} = 9 / 10 ∧
        (9 / 10 : ℝ) < 1 - (2 * (2 : ℝ) + 1) * Real.exp
          (-(n : ℝ) * (1 / 2 : ℝ) ^ 2 / ((2 + Real.sqrt ((1 : ℝ) + (0 : ℝ))) ^ 2 * J)) := by
  obtain ⟨n, hn, hexp⟩ := exists_nat_mul_exp_lt (M := 5) (by positivity : 0 < 36 * J)
  obtain ⟨hc, hco, hth, hr, hrr, ho, hlb, hfeas0, hex, huniq, hpm⟩ := tailMINLO_bundle hn
  obtain ⟨hsingle, hprod⟩ := tailMINLO_prob_of_event_iff hn
    (fun S ↦ (tailMINLO n).f Finset.univ (joinState (tailZSeq n S 1) 0) -
      (tailMINLO n).f Finset.univ (joinState (fun _ ↦ 4 * (n : ℤ)) 0) ≤ 1 / 2)
    fun S hS₀ ↦ by
      have hgap := (tailMINLO_gap_sets hn S hS₀).1
      by_cases h0 : ∃ i ∈ S 0, i.val = 0
      · simp only [h0, ite_true] at hgap; exact ⟨fun _ ↦ by linarith, fun hn0 ↦ absurd h0 hn0⟩
      · simp only [h0, ite_false] at hgap; exact ⟨fun _ ↦ h0, fun _ ↦ by linarith⟩
  refine ⟨n, hn, hc, hco, hth, hr, hrr, ho, hlb, hfeas0, hex, huniq, hpm, hsingle, hprod, ?_⟩
  rw [show -(n : ℝ) * (1 / 2 : ℝ) ^ 2 / ((2 + Real.sqrt ((1 : ℝ) + (0 : ℝ))) ^ 2 * J) =
      -(n : ℝ) / (36 * J) by rw [add_zero, Real.sqrt_one]; ring]
  linarith

/-- **Lower-bound tail refutation of `lem:lower_bound`**: for every constant `D > 0`, there
exists `n ≥ 1` (`N = 10 * n`, `p₁ = 1, p₂ = 0, m = 0`) such that the explicit instance
`tailMINLO n` satisfies all standing assumptions and uniquely terminates at `K = 2` (`T = 1`) for
every `S`, yet `etaStar P S zSeq θSeq 2 _ zStar 0 - f(z*; [N]) ≤ 1 / 2` has exact probability
`9 / 10`, strictly smaller than `1 - 2K * exp (-n * (1/2)^2 / ((1 + √(p₁ + p₂))^2 * D))`. -/
theorem not_lem_lower_bound_literal (D : ℝ) (hD : 0 < D) :
    ∃ n : ℕ, 1 ≤ n ∧
      let N : ℕ := 10 * n
      let P : DataDrivenMINLO 1 0 N 0 :=
        { Z := {fun _ ↦ (0 : ℤ), fun _ ↦ 4 * (n : ℤ)}, g := Fin.elim0, n := n,
          Theta := {(0 : EuclideanSpace ℝ (Fin 0))},
          f := fun S x ↦ ((4 * (n : ℝ) - x.ofLp 0) / (4 * (n : ℝ))) ^ 2 +
            (if S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 then (n : ℝ)⁻¹ else 0) *
              (x.ofLp 0 - (x.ofLp 0) ^ 2 / (4 * (n : ℝ))) }
      let z₀ : Fin 1 → ℤ := fun _ ↦ 0; let θ₀ : EuclideanSpace ℝ (Fin 0) := 0; let lb : ℝ := 0
      let zStar : Fin 1 → ℤ := fun _ ↦ 4 * (n : ℤ); let θStar : EuclideanSpace ℝ (Fin 0) := 0
      let zSeq : (ℕ → Finset (Fin N)) → ℕ → Fin 1 → ℤ := fun S t ↦
        if t = 0 then z₀ else if S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 then z₀ else zStar
      let θSeq : (ℕ → Finset (Fin N)) → ℕ → EuclideanSpace ℝ (Fin 0) := fun _ _ ↦ 0
      let ηSeq : (ℕ → Finset (Fin N)) → ℕ → ℝ := fun S t ↦
        if t = 0 then 0 else if S 0 ≠ Finset.univ ∧ ∃ i ∈ S 0, i.val = 0 then 1 else 0
      AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
        AssRandom P 0 1 ∧ AssRandomRepaired P 0 1 ∧
        IsOptimalSolution P zStar θStar ∧
        (∀ z θ, IsFeasible P z θ → lb ≤ P.f Finset.univ (joinState z θ)) ∧
        IsFeasible P z₀ θ₀ ∧
        (∀ S, IsStochasticCuttingPlaneExec P z₀ θ₀ lb S (zSeq S) (θSeq S) (ηSeq S) ∧
          ¬ IsTerminationStep P S (zSeq S) (θSeq S) (ηSeq S) 0 ∧
          IsTerminationStep P S (zSeq S) (θSeq S) (ηSeq S) 1) ∧
        (∀ S zSeq' θSeq' ηSeq',
          IsStochasticCuttingPlaneExec P z₀ θ₀ lb S zSeq' θSeq' ηSeq' →
          ¬ IsTerminationStep P S zSeq' θSeq' ηSeq' 0 ∧
            IsTerminationStep P S zSeq' θSeq' ηSeq' 1 ∧
            zSeq' 1 = zSeq S 1 ∧ θSeq' 1 = 0 ∧ ηSeq' 1 = ηSeq S 1) ∧
        IsProbabilityMeasure (uniformSubsetMeasure (Fin N) n) ∧
        (∀ S_rest : ℕ → Finset (Fin N),
          let mkS := fun (S₀ : Finset (Fin N)) (t : ℕ) ↦ if t = 0 then S₀ else S_rest t
          (uniformSubsetMeasure (Fin N) n).real
            {S₀ | etaStar P (mkS S₀) (zSeq (mkS S₀)) (θSeq (mkS S₀)) 2
                (Nat.succ_pos 1) zStar θStar -
              P.f Finset.univ (joinState zStar θStar) ≤ 1 / 2} = 9 / 10) ∧
        ((uniformSubsetMeasure (Fin N) n).prod (uniformSubsetMeasure (Fin N) n)).real
          {p | let S := fun t : ℕ ↦ if t = 0 then p.1 else p.2
            etaStar P S (zSeq S) (θSeq S) 2 (Nat.succ_pos 1) zStar θStar -
              P.f Finset.univ (joinState zStar θStar) ≤ 1 / 2} = 9 / 10 ∧
        (9 / 10 : ℝ) < 1 - (2 * (2 : ℝ)) * Real.exp
          (-(n : ℝ) * (1 / 2 : ℝ) ^ 2 / ((1 + Real.sqrt ((1 : ℝ) + (0 : ℝ))) ^ 2 * D)) := by
  obtain ⟨n, hn, hexp⟩ := exists_nat_mul_exp_lt (M := 4) (by positivity : 0 < 16 * D)
  obtain ⟨hc, hco, hth, hr, hrr, ho, hlb, hfeas0, hex, huniq, hpm⟩ := tailMINLO_bundle hn
  obtain ⟨hsingle, hprod⟩ := tailMINLO_prob_of_event_iff hn
    (fun S ↦ etaStar (tailMINLO n) S (tailZSeq n S) (fun _ ↦ 0) 2 (Nat.succ_pos 1)
        (fun _ ↦ 4 * (n : ℤ)) 0 -
      (tailMINLO n).f Finset.univ (joinState (fun _ ↦ 4 * (n : ℤ)) 0) ≤ 1 / 2)
    fun S hS₀ ↦ by
      have hgap := (tailMINLO_gap_sets hn S hS₀).2
      by_cases h0 : ∃ i ∈ S 0, i.val = 0
      · simp only [h0, ite_true] at hgap; exact ⟨fun _ ↦ by linarith, fun hn0 ↦ absurd h0 hn0⟩
      · simp only [h0, ite_false] at hgap; exact ⟨fun _ ↦ h0, fun _ ↦ by linarith⟩
  refine ⟨n, hn, hc, hco, hth, hr, hrr, ho, hlb, hfeas0, hex, huniq, hpm, hsingle, hprod, ?_⟩
  rw [show -(n : ℝ) * (1 / 2 : ℝ) ^ 2 / ((1 + Real.sqrt ((1 : ℝ) + (0 : ℝ))) ^ 2 * D) =
      -(n : ℝ) / (16 * D) by rw [add_zero, Real.sqrt_one]; ring]
  linarith

end TailRefutations

end Papers.arxiv_2103_02506
