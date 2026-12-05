module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2105_12597.Estimator
public import Papers.arxiv_2105_12597.Mixing

/-!
# Distributed Zeroth-Order Stochastic Optimization: Genuine-Carrier Source Discrepancy Witnesses

Concrete genuine-carrier counterexamples illustrating the statement discrepancies documented for
Wenjie Li and Mohamad Assaad, *Distributed Zeroth-Order Stochastic Optimization in Time-varying
Networks* (`arXiv:2105.12597v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_12597.counterexample_assumptionA1_without_selfLoops`
* `Papers.arxiv_2105_12597.counterexample_singleRaySet_query_and_monotonicity`
* `Papers.arxiv_2105_12597.counterexample_spherical_smoothing_S2_and_beta_factor`
* `Papers.arxiv_2105_12597.counterexample_vanishing_disagreement_gt_for_c3_gt_one`
* `Papers.arxiv_2105_12597.counterexample_unnormalized_timeAvg_divergence_bound`
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti.Probability Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### 1. Bipartite Network Without Positive Self-Loops -/

section BipartiteSelfLoopCounterexample

private def bipMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.val < 2) ≠ (j.val < 2) then (1 / 2 : ℝ) else 0

private def samePartMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.val < 2) = (j.val < 2) then (1 / 2 : ℝ) else 0

private lemma bipMatrix_mem_doublyStochastic : bipMatrix ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic]; refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [bipMatrix]
  · ext i; fin_cases i <;> norm_num [bipMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext j; fin_cases j <;> norm_num [bipMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma bipMatrix_mul_self : bipMatrix * bipMatrix = samePartMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [bipMatrix, samePartMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma bipMatrix_mul_samePart : bipMatrix * samePartMatrix = bipMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [bipMatrix, samePartMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma transitionProd_bip_odd (m : ℕ) :
    Matrix.transitionProd (fun _ ↦ bipMatrix) 1 (2 * m + 1) = bipMatrix := by
  induction m with
  | zero => exact Matrix.transitionProd_one _ 1
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Matrix.transitionProd_succ,
      Matrix.transitionProd_succ, ih, bipMatrix_mul_self, bipMatrix_mul_samePart]

private lemma bipMatrix_window_stronglyConnected (t₀ : ℕ) :
    (Digraph.ofArcSet {(i, j) : Fin 4 × Fin 4 |
      ∃ t ∈ Finset.Ico t₀ (t₀ + 1), 0 < bipMatrix i j}).IsStronglyConnected := by
  have harc : ∀ i j : Fin 4, 0 < bipMatrix i j →
      (Digraph.ofArcSet {(u, v) : Fin 4 × Fin 4 |
        ∃ t ∈ Finset.Ico t₀ (t₀ + 1), 0 < bipMatrix u v}).Adj i j :=
    fun i j hpos ↦ ⟨t₀, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self t₀⟩, hpos⟩
  intro u v
  by_cases h : (u.val < 2) ≠ (v.val < 2)
  · exact Relation.ReflTransGen.single
      (harc u v (by fin_cases u <;> fin_cases v <;> simp_all [bipMatrix]))
  · push Not at h
    let w : Fin 4 := if u.val < 2 then 2 else 0
    have huw : 0 < bipMatrix u w := by fin_cases u <;> norm_num [bipMatrix, w]
    have hwv : 0 < bipMatrix w v := by fin_cases u <;> fin_cases v <;> simp_all [bipMatrix, w]
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (harc u w huw)) (harc w v hwv)

private lemma nedic_bip_constants :
    nedicRho 4 1 (1 / 2) = 18 / 7 ∧ nedicEta 4 1 (1 / 2) ^ 3 = 7 / 8 ∧
      disagreementBoundConst 4 1 (1 / 2) 1 1 1 < 250 := by
  have hρ : nedicRho 4 1 (1 / 2) = 18 / 7 := by rw [nedicRho_def]; norm_num
  have hη3 : nedicEta 4 1 (1 / 2) ^ 3 = 7 / 8 := by
    rw [nedicEta_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨hρ, hη3, ?_⟩
  let η := nedicEta 4 1 (1 / 2)
  have hη_pos : 0 < η := nedicEta_pos (by omega) le_rfl (by norm_num) (by norm_num)
  have hη_lt : η < 1 := nedicEta_lt_one (by omega) le_rfl (by norm_num) (by norm_num)
  have hcub : (1 - η) * (1 + η + η ^ 2) = 1 / 8 := by
    calc (1 - η) * (1 + η + η ^ 2) = 1 - η ^ 3 := by ring
      _ = 1 / 8 := by dsimp [η]; rw [hη3]; norm_num
  have h1mη : 1 / 24 < 1 - η := by nlinarith [sq_nonneg η]
  have hfrac : η / (1 - η) < 24 := by rw [div_lt_iff₀ (sub_pos.mpr hη_lt)]; linarith
  rw [disagreementBoundConst_def, hρ]
  change (2 + (4 : ℝ) * (18 / 7) * (η / (1 - η))) * 1 * (1 / 1) < 250; linarith

private lemma smul_e0_mem_ballErodedSet_300 {c : ℝ} (hc : |c| ≤ 299) :
    c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈
      ballErodedSet (Metric.closedBall 0 300) 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [mem_ballErodedSet_iff]; refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀]; linarith
  · rw [Metric.mem_closedBall, dist_zero_right, one_smul]
    have htri := norm_add_le (c • e₀) v
    rw [norm_smul, Real.norm_eq_abs, he₀, hv] at htri; dsimp only [e₀] at htri; linarith

private def bipSign (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

private lemma bipMatrix_sum_bipSign (i : Fin 4) :
    ∑ j : Fin 4, bipMatrix i j * bipSign j = -bipSign i := by
  fin_cases i <;> norm_num [bipMatrix, bipSign, Fin.sum_univ_four]

private lemma sum_bipSign_eq_zero : ∑ i : Fin 4, bipSign i = 0 := by
  norm_num [bipSign, Fin.sum_univ_four]

private lemma dzoscoBallIter_bip_eq {t : ℕ} (ht1 : 1 ≤ t) (ht260 : t ≤ 260) (i : Fin 4) :
    dzoscoBallIter (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 300) (fun _ ↦ bipMatrix)
      (fun j _ (_ : Unit) ↦ if j.val < 2 then (1 : ℝ) else -1) 1 1
      (fun _ s (_ : Unit) ↦ (-1 : ℝ) ^ s • EuclideanSpace.single 0 1)
      (fun _ _ _ ↦ ()) t () i =
      ((-1 : ℝ) ^ t * ((t : ℝ) - 1) * bipSign i) • EuclideanSpace.single 0 1 := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 300
  let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ bipMatrix
  let F : Fin 4 → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
    fun j _ _ ↦ if j.val < 2 then (1 : ℝ) else -1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ν : Fin 4 → ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ s _ ↦ (-1 : ℝ) ^ s • e₀
  let ξ : Fin 4 → ℕ → Unit → Unit := fun _ _ _ ↦ ()
  induction t, ht1 using Nat.le_induction generalizing i with
  | base => rw [dzoscoBallIter_def, dzoscoIter_one]; simp
  | succ s hs ih =>
    have hs_le : s ≤ 260 := by omega
    rw [dzoscoBallIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ hs,
      ← dzoscoBallIter_def K A F 1 1 ν ξ]
    have hsum : ∑ j : Fin 4, A s i j • dzoscoBallIter K A F 1 1 ν ξ s () j =
        ((-1 : ℝ) ^ (s + 1) * ((s : ℝ) - 1) * bipSign i) • e₀ := by
      have h1 : ∑ j : Fin 4, A s i j • dzoscoBallIter K A F 1 1 ν ξ s () j =
          ∑ j : Fin 4, (bipMatrix i j * ((-1 : ℝ) ^ s * ((s : ℝ) - 1) * bipSign j)) • e₀ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [ih hs_le, smul_smul]
      rw [h1, ← Finset.sum_smul]; congr 1
      have hfactor : ∑ j : Fin 4, bipMatrix i j * ((-1 : ℝ) ^ s * ((s : ℝ) - 1) * bipSign j) =
          (-1 : ℝ) ^ s * ((s : ℝ) - 1) * ∑ j : Fin 4, bipMatrix i j * bipSign j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, bipMatrix_sum_bipSign, pow_succ]; ring
    have hgrad : (1 : ℝ) • singlePointGradEst (F i) 1
          (dzoscoBallIter K A F 1 1 ν ξ s () i) (ν i s ()) () =
        ((-1 : ℝ) ^ s * bipSign i) • e₀ := by
      rw [one_smul, singlePointGradEst_def]; simp [F, ν, bipSign, smul_smul, mul_comm]
    have harg : ∑ j : Fin 4, A s i j • dzoscoBallIter K A F 1 1 ν ξ s () j -
          (1 : ℝ) • singlePointGradEst (F i) 1
            (dzoscoBallIter K A F 1 1 ν ξ s () i) (ν i s ()) () =
        ((-1 : ℝ) ^ (s + 1) * (((s + 1 : ℕ) : ℝ) - 1) * bipSign i) • e₀ := by
      rw [hsum, hgrad, ← sub_smul]; congr 1; push_cast; rw [pow_succ]; ring
    rw [harg]; refine Optimization.metricProj_eq_self (smul_e0_mem_ballErodedSet_300 ?_)
    have hb : |bipSign i| = 1 := by fin_cases i <;> norm_num [bipSign]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, hb, one_mul, mul_one]
    push_cast; rw [add_sub_cancel_right, abs_of_nonneg (Nat.cast_nonneg s)]
    exact_mod_cast (show s ≤ 299 by omega)

/-- Complete bipartite communication matrix on `4` nodes (`arxiv_siam.tex`, lines 270–276,
463–469, 861–868): satisfies double stochasticity, positive-entry threshold `a = 1 / 2` with
entries strictly below `1`, and `1`-periodic strong connectivity, yet without positive self-loops
refutes both geometric transition-matrix mixing and constant-step consensus disagreement on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem counterexample_assumptionA1_without_selfLoops :
    let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if (i.val < 2) ≠ (j.val < 2) then (1 / 2 : ℝ) else 0
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 300
    let F : Fin 4 → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
      fun i _ _ ↦ if i.val < 2 then (1 : ℝ) else -1
    let ν : Fin 4 → ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun _ s _ ↦ (-1 : ℝ) ^ s • EuclideanSpace.single 0 1
    let ξ : Fin 4 → ℕ → Unit → Unit := fun _ _ _ ↦ ()
    (∀ t, A t ∈ doublyStochastic ℝ (Fin 4)) ∧
      (∀ t (i j : Fin 4), 0 < A t i j → (1 / 2 : ℝ) ≤ A t i j ∧ A t i j < 1) ∧
      (∀ t₀ : ℕ, (Digraph.ofArcSet {(i, j) : Fin 4 × Fin 4 |
        ∃ t ∈ Finset.Ico t₀ (t₀ + 1), 0 < A t i j}).IsStronglyConnected) ∧
      Matrix.IsPeriodicStronglyConnected A 1 ∧
      (∃ k s : ℕ, ∃ i j : Fin 4, 1 ≤ s ∧ s ≤ k ∧
        nedicRho 4 1 (1 / 2) * nedicEta 4 1 (1 / 2) ^ (k - s) <
          |(Matrix.timeVaryingTransition A k s) i j - (4 : ℝ)⁻¹|) ∧
      IsClosed K ∧ Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ ballErodedSet K 1 ∧
      (∀ x ∈ K, ‖x‖ ≤ 300) ∧ (∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ 1) ∧ (∀ j s, ‖ν j s ()‖ = 1) ∧
      disagreementBoundConst 4 1 (1 / 2) 1 1 1 <
        ‖dzoscoBallIter K A F 1 1 ν ξ 260 () 0 -
          nodeAvg (dzoscoBallIter K A F 1 1 ν ξ) 260 ()‖ := by
  intro A K F ν ξ
  have hA_eq : A = fun _ ↦ bipMatrix := rfl
  obtain ⟨hρ, hη3, hδ_lt⟩ := nedic_bip_constants
  have hconn : ∀ t₀ : ℕ, (Digraph.ofArcSet {(i, j) : Fin 4 × Fin 4 |
      ∃ t ∈ Finset.Ico t₀ (t₀ + 1), 0 < A t i j}).IsStronglyConnected :=
    bipMatrix_window_stronglyConnected
  refine ⟨fun _ ↦ bipMatrix_mem_doublyStochastic, ?_, hconn,
    isPeriodicStronglyConnected_of_forall_Ico le_rfl hconn, ?_,
    Metric.isClosed_closedBall, convex_closedBall 0 300, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i j hpos; fin_cases i <;> fin_cases j <;> simp [A] at hpos ⊢ <;> norm_num
  · refine ⟨61, 1, 0, 0, le_rfl, by omega, ?_⟩
    have hΦ : (Matrix.timeVaryingTransition A 61 1) 0 0 = 0 := by
      rw [hA_eq, Matrix.timeVaryingTransition_of_le _ (by omega),
        show 61 + 1 - 1 = 2 * 30 + 1 by omega, transitionProd_bip_odd]; norm_num [bipMatrix]
    have hpow : nedicEta 4 1 (1 / 2) ^ (61 - 1) = (7 / 8 : ℝ) ^ 20 := by
      rw [show 61 - 1 = 3 * 20 by omega, pow_mul, hη3]
    rw [hΦ, hρ, hpow]; norm_num
  · have h0 := smul_e0_mem_ballErodedSet_300 (c := 0) (by norm_num); rwa [zero_smul] at h0
  · intro x hx; simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
  · intro j _ _ _; fin_cases j <;> norm_num [F]
  · intro _ s; rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp [PiLp.norm_single]
  · have hθ260 : ∀ i : Fin 4, dzoscoBallIter K A F 1 1 ν ξ 260 () i =
        ((259 : ℝ) * bipSign i) • EuclideanSpace.single 0 1 := fun i ↦ by
      change dzoscoBallIter (Metric.closedBall 0 300) (fun _ ↦ bipMatrix) F 1 1 ν ξ 260 () i = _
      rw [dzoscoBallIter_bip_eq (t := 260) (by omega) le_rfl i]; norm_num
    have havg : nodeAvg (dzoscoBallIter K A F 1 1 ν ξ) 260 () = 0 := by
      rw [nodeAvg_apply]
      simp_rw [hθ260, ← Finset.sum_smul, ← Finset.mul_sum, sum_bipSign_eq_zero, mul_zero,
        zero_smul, smul_zero]
    have h0 : dzoscoBallIter K A F 1 1 ν ξ 260 () 0 =
        (259 : ℝ) • EuclideanSpace.single 0 1 := by rw [hθ260 0]; norm_num [bipSign]
    have hnorm : ‖dzoscoBallIter K A F 1 1 ν ξ 260 () 0 -
        nodeAvg (dzoscoBallIter K A F 1 1 ν ξ) 260 ()‖ = 259 := by
      rw [h0, havg, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp [PiLp.norm_single]
    linarith

end BipartiteSelfLoopCounterexample

/-! ### 2. Single-Ray Shift Versus Minkowski Box Erosion -/

section SingleRayCounterexample

private lemma mem_closedBall_zero_fin2_iff {R : ℝ} (hR : 0 ≤ R)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Metric.closedBall 0 R ↔ (v 0) ^ 2 + (v 1) ^ 2 ≤ R ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact ⟨fun h ↦ by nlinarith [pow_le_pow_left₀ (norm_nonneg v) h 2],
    fun h ↦ by nlinarith [norm_nonneg v]⟩

/-- On `K = closedBall 0 2 ⊆ ℝ²` with `V = 1`, `β₁ = 1`, and `β₂ = 1 / 2`, the single-ray shift
`{x | x + β • (V • 1) ∈ K}` (`arxiv_siam.tex`, lines 398, 829) neither keeps `x + β₁ • ν` inside
`K` for all `ν ∈ perturbationBox 2 1` nor satisfies `K_ray β₁ ⊆ K_ray β₂` as `β` decreases. -/
theorem counterexample_singleRaySet_query_and_monotonicity :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let K_ray : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun β ↦ {x : EuclideanSpace ℝ (Fin 2) | x + β • ((1 : ℝ) • ones) ∈ K}
    IsClosed K ∧ Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ K ∧ (∀ x ∈ K, ‖x‖ ≤ 2) ∧
      (∃ x ∈ K ∩ K_ray 1, ∃ ν ∈ perturbationBox 2 1, x + (1 : ℝ) • ν ∉ K) ∧
      ¬ (K_ray 1 ⊆ K_ray (1 / 2)) := by
  intro K ones K_ray
  have hK : K = Metric.closedBall 0 2 := rfl
  have hray (x : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
      x ∈ K_ray β ↔ x + β • ((1 : ℝ) • ones) ∈ K := Iff.rfl
  refine ⟨Metric.isClosed_closedBall, convex_closedBall 0 2,
    Metric.mem_closedBall_self (by norm_num),
    fun x hx ↦ by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![-3 / 2, 0], ⟨?_, ?_⟩, WithLp.toLp 2 ![-1, 0], ?_, ?_⟩
    · rw [hK, mem_closedBall_zero_fin2_iff (by norm_num)]; norm_num
    · rw [hray, hK, mem_closedBall_zero_fin2_iff (by norm_num)]; norm_num [ones]
    · rw [mem_perturbationBox_iff]; intro m; fin_cases m <;> norm_num
    · rw [hK, mem_closedBall_zero_fin2_iff (by norm_num)]; norm_num
  · intro hsub
    have hy1 : WithLp.toLp 2 ![-2, -2] ∈ K_ray 1 := by
      rw [hray, hK, mem_closedBall_zero_fin2_iff (by norm_num)]; norm_num [ones]
    have hy2 : WithLp.toLp 2 ![-2, -2] ∉ K_ray (1 / 2) := by
      rw [hray, hK, mem_closedBall_zero_fin2_iff (by norm_num)]; norm_num [ones]
    exact hy2 (hsub hy1)

end SingleRayCounterexample

/-! ### 3. Non-Uniform Unit Perturbations and Spherical Estimator Scaling -/

section SphericalSmoothingCounterexample

private lemma gradient_smoothedLocalCost_coord1 (β : ℝ) :
    gradient (smoothedLocalCost β (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1)) 0 =
      EuclideanSpace.single 1 1 := by
  let μB := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1
  have : IsProbabilityMeasure μB := isProbabilityMeasure_uniformBallMeasure zero_le_one
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ e₁
  let c₀ : ℝ := ∫ w : EuclideanSpace ℝ (Fin 2), β * w 1 ∂μB
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦ β * w 1) μB := by
    refine Integrable.of_bound
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).aestronglyMeasurable
      |β| ?_
    filter_upwards [ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin 2)) 1] with w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw; rw [Real.norm_eq_abs, abs_mul]
    have hw1 : |w 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
    exact (mul_le_mul_of_nonneg_left (hw1.trans hw) (abs_nonneg β)).trans_eq (mul_one _)
  have hfn : smoothedLocalCost β (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) =
      fun θ ↦ L θ + c₀ := by
    ext θ; rw [smoothedLocalCost_apply]
    have hsplit : (fun w : EuclideanSpace ℝ (Fin 2) ↦ (θ + β • w) 1) = fun w ↦ θ 1 + β * w 1 :=
      funext fun w ↦ by simp
    rw [hsplit, integral_add (integrable_const (θ 1)) hint, integral_const, probReal_univ,
      one_smul]
    have hL : L θ = θ 1 := by
      change ⟪e₁, θ⟫ = θ 1; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
    rw [hL]
  have hgrad : HasGradientAt
      (smoothedLocalCost β (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1)) e₁ 0 := by
    rw [hfn, hasGradientAt_iff_hasFDerivAt]; exact L.hasFDerivAt.add_const c₀
  exact hgrad.gradient

private lemma integral_symmDirac_e0 (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∫ v, g v ∂((1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) =
      (1 / 2 : ℝ) • g e₀ + (1 / 2 : ℝ) • g (-e₀) := by
  intro e₀
  have hi₁ : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac e₀) :=
    (integrable_dirac (a := e₀) eNorm_lt_top).smul_measure (by norm_num)
  have hi₂ : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)) :=
    (integrable_dirac (a := -e₀) eNorm_lt_top).smul_measure (by norm_num)
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]

/-- On `K = closedBall 0 2 ⊆ ℝ²` with `f_i θ = θ 1` (`arxiv_siam.tex`, lines 334–336, 380): (a)
a symmetric two-point Dirac law along coordinate `0` satisfies
zero mean and unit norm a.e., yet its directional expectation vanishes rather than equaling
`(β / 2) • gradient (smoothedLocalCost β f_i) 0` for every `β > 0`; and (b) under
`uniformSphereMeasure`, the unscaled spherical integral differs from the expected
`singlePointGradEst` by the factor `1 / β` whenever `β > 0` and `β ≠ 1` (e.g. `β = 1 / 2`). -/
theorem counterexample_spherical_smoothing_S2_and_beta_factor :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let f_i : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ θ 1
    let F_i : EuclideanSpace ℝ (Fin 2) → Unit → ℝ := fun θ _ ↦ θ 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
    ConvexOn ℝ K f_i ∧ LipschitzOnWith 1 f_i K ∧ (∀ θ ∈ K, |f_i θ| ≤ 2) ∧
      IsProbabilityMeasure μν ∧ (∀ᵐ v ∂μν, ‖v‖ = 1) ∧ (∫ v, v ∂μν = 0) ∧
      (∀ β : ℝ, 0 < β →
        (β / 2 : ℝ) • gradient (smoothedLocalCost β f_i) 0 ≠
          ∫ v, f_i (0 + β • v) • v ∂μν) ∧
      (∀ β : ℝ, 0 < β → β ≠ 1 →
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F_i (0 + β • u.val) () • u.val
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ≠
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            singlePointGradEst F_i β 0 u.val ()
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ∧
      ((∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F_i (0 + (1 / 2 : ℝ) • u.val) () • u.val
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ≠
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          singlePointGradEst F_i (1 / 2) 0 u.val ()
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  intro K f_i F_i e₀ μν
  let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hspec : ∀ β : ℝ, 0 < β → β ≠ 1 →
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F_i (0 + β • u.val) () • u.val ∂μS) ≠
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          singlePointGradEst F_i β 0 u.val () ∂μS := by
    intro β hβ hβ1 heq
    have hlhs : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F_i (0 + β • u.val) () • u.val ∂μS) = (β / 2 : ℝ) • EuclideanSpace.single 1 1 := by
      have hsph := (sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost
        (M := 2) (by omega) hβ (f_i := f_i)
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous 0).symm
      rwa [Nat.cast_ofNat, gradient_smoothedLocalCost_coord1 β] at hsph
    have hrhs : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        singlePointGradEst F_i β 0 u.val () ∂μS) = (1 / 2 : ℝ) • EuclideanSpace.single 1 1 := by
      have hfn : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            singlePointGradEst F_i β 0 u.val ()) =
          fun u ↦ β⁻¹ • (F_i (0 + β • u.val) () • u.val) :=
        funext fun u ↦ by rw [singlePointGradEst_def, div_eq_inv_mul, mul_smul]
      rw [hfn, integral_smul, hlhs, smul_smul,
        show β⁻¹ * (β / 2) = (1 / 2 : ℝ) by field_simp [hβ.ne']]
    rw [hlhs, hrhs] at heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hcoord
    exact hβ1 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hspec, hspec (1 / 2) (by norm_num) (by norm_num)⟩
  · refine ⟨convex_closedBall 0 2, fun x _ y _ a b _ _ _ ↦ ?_⟩; simp [f_i, smul_eq_mul]
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [f_i, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  · intro θ hθ
    have hθ' : ‖θ‖ ≤ 2 := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hθ
    have hc : |f_i θ| ≤ ‖θ‖ := by simpa [f_i, Real.norm_eq_abs] using PiLp.norm_apply_le θ 1
    exact hc.trans hθ'
  · rw [isProbabilityMeasure_iff]
    simp only [μν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  · rw [ae_iff]
    have hms : MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | ¬ ‖v‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).isOpen_compl.measurableSet
    simp only [μν, add_apply, smul_apply, Measure.dirac_apply' _ hms]
    have h1 : e₀ ∉ {v : EuclideanSpace ℝ (Fin 2) | ¬ ‖v‖ = 1} := by simp [he₀_norm]
    have h2 : -e₀ ∉ {v : EuclideanSpace ℝ (Fin 2) | ¬ ‖v‖ = 1} := by simp [he₀_norm]
    simp [h1, h2]
  · change ∫ v, id v ∂μν = 0; rw [integral_symmDirac_e0 id]; dsimp only [id, e₀]; module
  · intro β hβ heq
    have hrhs : ∫ v, f_i (0 + β • v) • v ∂μν = 0 := by
      rw [integral_symmDirac_e0 (fun v ↦ f_i (0 + β • v) • v)]; simp [f_i]
    rw [gradient_smoothedLocalCost_coord1 β, hrhs] at heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      PiLp.zero_apply] at hcoord
    linarith

end SphericalSmoothingCounterexample

/-! ### 4. Vanishing-Step Disagreement Above Exponent Ratio Threshold -/

section VanishingExponentCounterexample

private lemma norm_le_one_mem_erodedSet_half {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    x ∈ erodedSet (Metric.closedBall 0 2) 1 (1 / 2) := by
  have hsqrt2 : Real.sqrt (2 : ℕ) * 1 ≤ 2 := by
    rw [Nat.cast_ofNat, mul_one, Real.sqrt_le_iff]; norm_num
  rw [mem_erodedSet_iff]; refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; linarith
  · have hw_norm : ‖w‖ ≤ 2 :=
      (norm_le_sqrt_mul_of_mem_perturbationBox zero_le_one hw).trans hsqrt2
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le x ((1 / 2 : ℝ) • w)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri; linarith

private lemma lazyTwoMatrix_props :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    W ∈ doublyStochastic ℝ (Fin 2) ∧ (∀ i : Fin 2, 0 < W i i) ∧
      (∀ i j : Fin 2, 0 < W i j → (1 / 4 : ℝ) ≤ W i j ∧ W i j < 1) ∧
      ∀ t₀ : ℕ, (Digraph.ofArcSet {(i, j) : Fin 2 × Fin 2 |
        ∃ t ∈ Finset.Ico t₀ (t₀ + 1), 0 < W i j}).IsStronglyConnected := by
  intro W; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_doublyStochastic]; refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W]
    · ext i; fin_cases i <;> norm_num [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> norm_num [W, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [W]
  · intro i j _; fin_cases i <;> fin_cases j <;> norm_num [W]
  · intro t₀ u v
    refine Relation.ReflTransGen.single ⟨t₀, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self t₀⟩, ?_⟩
    fin_cases u <;> fin_cases v <;> norm_num [W]

/-- Two-node genuine D-ZOSCO trajectory on `K = closedBall 0 2 ⊆ ℝ²` (`arxiv_siam.tex`, lines
451–462, 892): satisfies all standing network, positive self-loop,
feasible-set, bounded-cost, and box-perturbation hypotheses with `c₁ = 20`, `c₂ = 0`, and
`c₃ = 20 > 1`, yet strictly exceeds `disagreementBoundVanishing` at iteration `t = 3`. -/
theorem counterexample_vanishing_disagreement_gt_for_c3_gt_one :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
      fun i _ _ ↦ if i.val = 0 then (1 : ℝ) else -1
    let α : ℕ → ℝ := fun s ↦ (1 / 2 : ℝ) * (s : ℝ) ^ (-20 : ℝ)
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let ν : Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun _ s _ ↦ if s = 1 then EuclideanSpace.single 0 1 else 0
    let ξ : Fin 2 → ℕ → Unit → Unit := fun _ _ _ ↦ ()
    (∀ s, A s ∈ doublyStochastic ℝ (Fin 2)) ∧
      (∀ s (i : Fin 2), 0 < A s i i) ∧
      (∀ s (i j : Fin 2), 0 < A s i j → (1 / 4 : ℝ) ≤ A s i j ∧ A s i j < 1) ∧
      Matrix.IsPeriodicStronglyConnected A 1 ∧
      IsClosed K ∧ Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ erodedSet K 1 (β 1) ∧
      (∀ j, ∀ x ∈ K, ∀ z, |F j x z| ≤ 1) ∧
      (∀ s, 1 ≤ s → α s = (1 / 2 : ℝ) * (s : ℝ) ^ (-20 : ℝ) ∧
        β s = (1 / 2 : ℝ) * (s : ℝ) ^ (-(0 : ℝ))) ∧
      (∀ j s, ν j s () ∈ perturbationBox 2 1) ∧
      disagreementBoundVanishing 2 1 2 (1 / 4) 20 1 1 α β 3 <
        ‖dzoscoBoxIter K 1 A F α β ν ξ 3 () 0 -
          nodeAvg (dzoscoBoxIter K 1 A F α β ν ξ) 3 ()‖ := by
  intro A K F α β ν ξ
  obtain ⟨hW_ds, hW_diag, hW_lb, hW_conn⟩ := lazyTwoMatrix_props
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨fun _ ↦ hW_ds, fun _ ↦ hW_diag, fun _ ↦ hW_lb,
    isPeriodicStronglyConnected_of_forall_Ico le_rfl hW_conn,
    Metric.isClosed_closedBall, convex_closedBall 0 2,
    norm_le_one_mem_erodedSet_half (by simp), ?_, ?_, ?_, ?_⟩
  · intro j _ _ _; fin_cases j <;> norm_num [F]
  · intro s _; exact ⟨rfl, by simp [β]⟩
  · intro _ s; rw [mem_perturbationBox_iff]
    intro m; by_cases hs : s = 1 <;> fin_cases m <;> simp [ν, hs]
  · have hα1 : α 1 = 1 / 2 := by norm_num [α]
    have hθ2_0 : dzoscoBoxIter K 1 A F α β ν ξ 2 () 0 = -e₀ := by
      rw [dzoscoBoxIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ (t := 1) le_rfl]
      simp only [dzoscoIter_one, smul_zero, Finset.sum_const_zero, zero_sub,
        singlePointGradEst_def, hα1, β, ν, ↓reduceIte, F, Fin.val_zero]
      rw [show -((1 / 2 : ℝ) • ((1 / (1 / 2) : ℝ) • e₀)) = -e₀ by rw [smul_smul]; norm_num]
      exact Optimization.metricProj_eq_self (norm_le_one_mem_erodedSet_half (by simp [he₀]))
    have hθ2_1 : dzoscoBoxIter K 1 A F α β ν ξ 2 () 1 = e₀ := by
      rw [dzoscoBoxIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ (t := 1) le_rfl]
      simp only [dzoscoIter_one, smul_zero, Finset.sum_const_zero, zero_sub,
        singlePointGradEst_def, hα1, β, ν, ↓reduceIte, F, Fin.val_one, one_ne_zero]
      rw [show -((1 / 2 : ℝ) • ((-1 / (1 / 2) : ℝ) • e₀)) = e₀ by rw [smul_smul]; module]
      exact Optimization.metricProj_eq_self (norm_le_one_mem_erodedSet_half (by simp [he₀]))
    have hθ3_0 : dzoscoBoxIter K 1 A F α β ν ξ 3 () 0 = -(1 / 2 : ℝ) • e₀ := by
      rw [dzoscoBoxIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ (t := 2) (by omega)]
      simp_rw [← dzoscoBoxIter_def K 1 A F α β ν ξ]
      have hstep : ∑ j : Fin 2, A 2 0 j • dzoscoBoxIter K 1 A F α β ν ξ 2 () j -
            α 2 • singlePointGradEst (F 0) (β 2)
              (dzoscoBoxIter K 1 A F α β ν ξ 2 () 0) (ν 0 2 ()) () = -(1 / 2 : ℝ) • e₀ := by
        rw [Fin.sum_univ_two, hθ2_0, hθ2_1, singlePointGradEst_def]
        simp only [ν, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, smul_zero, sub_zero, A,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        module
      rw [hstep]; refine Optimization.metricProj_eq_self (norm_le_one_mem_erodedSet_half ?_)
      rw [norm_smul, Real.norm_eq_abs, he₀]; norm_num
    have hθ3_1 : dzoscoBoxIter K 1 A F α β ν ξ 3 () 1 = (1 / 2 : ℝ) • e₀ := by
      rw [dzoscoBoxIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ (t := 2) (by omega)]
      simp_rw [← dzoscoBoxIter_def K 1 A F α β ν ξ]
      have hstep : ∑ j : Fin 2, A 2 1 j • dzoscoBoxIter K 1 A F α β ν ξ 2 () j -
            α 2 • singlePointGradEst (F 1) (β 2)
              (dzoscoBoxIter K 1 A F α β ν ξ 2 () 1) (ν 1 2 ()) () = (1 / 2 : ℝ) • e₀ := by
        rw [Fin.sum_univ_two, hθ2_0, hθ2_1, singlePointGradEst_def]
        simp only [ν, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, smul_zero, sub_zero, A,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        module
      rw [hstep]; refine Optimization.metricProj_eq_self (norm_le_one_mem_erodedSet_half ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀]; norm_num
    have hrhs : ‖dzoscoBoxIter K 1 A F α β ν ξ 3 () 0 -
        nodeAvg (dzoscoBoxIter K 1 A F α β ν ξ) 3 ()‖ = 1 / 2 := by
      rw [nodeAvg_apply, Fin.sum_univ_two, hθ3_0, hθ3_1,
        show -(1 / 2 : ℝ) • e₀ - ((2 : ℕ) : ℝ)⁻¹ • (-(1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₀) =
          -(1 / 2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, he₀]; norm_num
    have hρ : nedicRho 2 1 (1 / 4) = 10 / 3 := by rw [nedicRho_def]; norm_num
    have hη : nedicEta 2 1 (1 / 4) = 3 / 4 := by rw [nedicEta_def]; norm_num
    have hαβ3 : α 3 / β 3 = ((3 : ℝ) ^ (20 : ℕ))⁻¹ := by
      dsimp only [α, β]; rw [Real.rpow_neg (by norm_num),
        show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hlhs : disagreementBoundVanishing 2 1 2 (1 / 4) 20 1 1 α β 3 < 1 / 2 := by
      rw [disagreementBoundVanishing_apply, hρ, hη, hαβ3,
        show (1 + 20 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    rwa [hrhs]

end VanishingExponentCounterexample

/-! ### 5. Unnormalized Temporal Sum Versus Node-and-Time Average -/

section UnnormalizedTimeAvgCounterexample

private lemma quadShifted_grad_and_strongConvex (θ_star : EuclideanSpace ℝ (Fin 2)) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2
    (∀ θ, HasGradientAt g (θ - θ_star) θ) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖gradient g x - gradient g y‖ ≤ 1 * ‖x - y‖) ∧
      StrongConvexOn K 1 g := by
  intro K g
  have hgrad : ∀ θ : EuclideanSpace ℝ (Fin 2), HasGradientAt g (θ - θ_star) θ := fun θ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun z ↦ z - θ_star)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) θ :=
      (hasFDerivAt_id θ).sub_const θ_star
    have hinn := (hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪z - θ_star, z - θ_star⟫) = g :=
      funext fun z ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hfn] at hinn; convert hinn using 1; ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_eq_mul]
    rw [real_inner_comm v (θ - θ_star)]; ring
  refine ⟨hgrad, fun x _ y _ ↦ ?_, ?_⟩
  · rw [(hgrad x).gradient, (hgrad y).gradient, sub_sub_sub_cancel_right, one_mul]
  · rw [strongConvexOn_iff_convex]
    have haff : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ -((InnerProductSpace.toDual ℝ _ θ_star) x) + (1 / 2 : ℝ) * ‖θ_star‖ ^ 2 := by
      ext x; dsimp only [g]
      rw [norm_sub_sq_real, InnerProductSpace.toDual_apply_apply, real_inner_comm]; ring
    rw [haff]; refine ⟨convex_closedBall 0 2, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination ((1 / 2 : ℝ) * ‖θ_star‖ ^ 2) * hab.symm

private lemma allQuarterMatrix_props :
    let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    W ∈ doublyStochastic ℝ (Fin 4) ∧ (∀ i : Fin 4, 0 < W i i) ∧
      Matrix.IsPeriodicStronglyConnected (fun _ ↦ W) 1 := by
  intro W
  have hconn : ∀ t₀ : ℕ, (Digraph.ofArcSet
      {(i, j) : Fin 4 × Fin 4 | ∃ t ∈ Finset.Ico t₀ (t₀ + 1), 0 < W i j}).IsStronglyConnected :=
    fun t₀ u v ↦ Relation.ReflTransGen.single
      ⟨t₀, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self t₀⟩, by norm_num [W]⟩
  refine ⟨?_, fun _ ↦ by norm_num [W], isPeriodicStronglyConnected_of_forall_Ico le_rfl hconn⟩
  rw [mem_doublyStochastic]; refine ⟨fun _ _ ↦ by norm_num [W], ?_, ?_⟩
  · ext i; norm_num [W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext j; norm_num [W, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- Four-node quadratic D-ZOSCO trajectory on `K = closedBall 0 2 ⊆ ℝ²` at horizon `T = 2`
(`arxiv_siam.tex`, lines 479, 514, 907, 1150): satisfies all
standing network, eroded-interior minimizer, `1`-strong convexity, and `1`-smoothness hypotheses,
yet the unnormalized sum `T⁻¹ • ∑_{t=1}^T ∑_{i=1}^N θ_i(t)` yields suboptimality `1 / 8 > 1 / 16`
while the normalized average `timeNodeAvg` satisfies `1 / 32 ≤ 1 / 16`. -/
theorem counterexample_unnormalized_timeAvg_divergence_bound :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let θ_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    let F : Fin 4 → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
      fun _ θ _ ↦ (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2
    let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ θ ↦ (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2
    let α : ℕ → ℝ := fun _ ↦ 4 / 9
    let β : ℕ → ℝ := fun _ ↦ 1 / 4
    let ν : Fin 4 → ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun _ s _ ↦ if s = 1 then -EuclideanSpace.single 0 1 else 0
    let ξ : Fin 4 → ℕ → Unit → Unit := fun _ _ _ ↦ ()
    let θ := dzoscoBoxIter K 1 A F α β ν ξ
    let θ_raw : EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℕ) 2, ∑ i : Fin 4, θ t () i
    let divRhs : ℝ :=
      (1 / (2 * (4 : ℝ) * (2 : ℝ))) *
        ∑ t ∈ Finset.Icc (1 : ℕ) 2, ∑ i : Fin 4, ‖θ t () i - θ_star‖ ^ 2
    (∀ s, A s ∈ doublyStochastic ℝ (Fin 4)) ∧ (∀ s (i : Fin 4), 0 < A s i i) ∧
      Matrix.IsPeriodicStronglyConnected A 1 ∧ IsClosed K ∧ Convex ℝ K ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ erodedSet K 1 (1 / 4) ∧
      θ_star ∈ erodedSet K 1 (1 / 4) ∧ IsMinOn (globalCost f) K θ_star ∧
      StrongConvexOn K 1 (globalCost f) ∧
      (∀ i, Differentiable ℝ (f i) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖gradient (f i) x - gradient (f i) y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ j s, ν j s () ∈ perturbationBox 2 1) ∧ θ_raw ∈ K ∧
      divRhs < globalCost f θ_raw - globalCost f θ_star ∧
      globalCost f (timeNodeAvg θ 2 ()) - globalCost f θ_star ≤ divRhs := by
  intro K θ_star A F f α β ν ξ θ θ_raw divRhs
  obtain ⟨hW_ds, hW_diag, hW_conn⟩ := allQuarterMatrix_props
  obtain ⟨hgrad, hsmooth, hsc⟩ := quadShifted_grad_and_strongConvex θ_star
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hθs_eq : θ_star = (1 / 2 : ℝ) • e₀ := by ext m; fin_cases m <;> simp [θ_star, e₀]
  have hθs_norm : ‖θ_star‖ = 1 / 2 := by
    rw [hθs_eq, norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
  have hero_quarter : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → x ∈ erodedSet K 1 (1 / 4) :=
    fun x hx ↦ erodedSet_antitone_beta (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      (norm_le_one_mem_erodedSet_half hx)
  have hglob_fn : globalCost f = fun x ↦ (1 / 2 : ℝ) * ‖x - θ_star‖ ^ 2 := by
    ext x; rw [globalCost_apply]; simp [f]
  have hglob_eq : ∀ x, globalCost f x = (1 / 2 : ℝ) * ‖x - θ_star‖ ^ 2 :=
    fun x ↦ congrFun hglob_fn x
  have hθ1 : ∀ i : Fin 4, θ 1 () i = 0 := fun i ↦ by
    dsimp only [θ]; rw [dzoscoBoxIter_def, dzoscoIter_one]
  have hθ2 : ∀ i : Fin 4, θ 2 () i = θ_star := fun i ↦ by
    dsimp only [θ]
    rw [dzoscoBoxIter_def, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ (t := 1) le_rfl]
    simp only [dzoscoIter_one, smul_zero, Finset.sum_const_zero, zero_sub,
      singlePointGradEst_def, α, β, ν, ↓reduceIte, zero_add]
    have hFval : F i ((1 / 4 : ℝ) • (-e₀)) () = 9 / 32 := by
      dsimp only [F]; rw [hθs_eq,
        show (1 / 4 : ℝ) • (-e₀) - (1 / 2 : ℝ) • e₀ = -(3 / 4 : ℝ) • e₀ by module,
        norm_smul, Real.norm_eq_abs, he₀]; norm_num
    rw [hFval, hθs_eq, show -((4 / 9 : ℝ) • (((9 / 32) / (1 / 4) : ℝ) • (-e₀))) =
      (1 / 2 : ℝ) • e₀ by module, ← hθs_eq]
    exact Optimization.metricProj_eq_self (hero_quarter θ_star (by linarith))
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hraw_eq : θ_raw = e₀ := by
    dsimp only [θ_raw]; rw [hIcc, Finset.sum_pair (by omega)]; simp_rw [hθ1, hθ2, hθs_eq]
    simp only [Finset.sum_const_zero, zero_add, Fin.sum_univ_four]; module
  have htna_eq : timeNodeAvg θ 2 () = (1 / 4 : ℝ) • e₀ := by
    rw [timeNodeAvg_apply, hIcc, Finset.sum_pair (by omega)]; simp_rw [hθ1, hθ2, hθs_eq]
    simp only [Finset.sum_const_zero, zero_add, Fin.sum_univ_four]; module
  have hrhs_eq : divRhs = 1 / 16 := by
    dsimp only [divRhs]; rw [hIcc, Finset.sum_pair (by omega)]
    simp_rw [hθ1, hθ2, zero_sub, norm_neg, hθs_norm, sub_self, norm_zero]
    norm_num [Fin.sum_univ_four]
  have hcost_star : globalCost f θ_star = 0 := by rw [hglob_eq, sub_self, norm_zero]; norm_num
  have hcost_raw : globalCost f θ_raw = 1 / 8 := by
    rw [hglob_eq, hraw_eq, hθs_eq, show e₀ - (1 / 2 : ℝ) • e₀ = (1 / 2 : ℝ) • e₀ by module,
      norm_smul, Real.norm_of_nonneg (by norm_num), he₀]; norm_num
  have hcost_tna : globalCost f (timeNodeAvg θ 2 ()) = 1 / 32 := by
    rw [hglob_eq, htna_eq, hθs_eq,
      show (1 / 4 : ℝ) • e₀ - (1 / 2 : ℝ) • e₀ = -(1 / 4 : ℝ) • e₀ by module,
      norm_smul, Real.norm_eq_abs, he₀]; norm_num
  refine ⟨fun _ ↦ hW_ds, fun _ ↦ hW_diag, hW_conn, Metric.isClosed_closedBall,
    convex_closedBall 0 2, hero_quarter 0 (by simp), hero_quarter θ_star (by linarith),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _; change globalCost f θ_star ≤ globalCost f x; rw [hcost_star, hglob_eq]; positivity
  · rwa [hglob_fn]
  · intro _; exact ⟨fun θ ↦ (hgrad θ).differentiableAt, hsmooth⟩
  · intro _ s; rw [mem_perturbationBox_iff]
    intro m; by_cases hs : s = 1 <;> fin_cases m <;> simp [ν, hs]
  · rw [hraw_eq, Metric.mem_closedBall, dist_zero_right, he₀]; norm_num
  · linarith
  · linarith

end UnnormalizedTimeAvgCounterexample

end Papers.arxiv_2105_12597
