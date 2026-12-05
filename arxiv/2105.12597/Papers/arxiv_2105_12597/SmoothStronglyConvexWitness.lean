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

public import Papers.arxiv_2105_12597.SmoothStronglyConvexRate

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Distributed Zeroth-Order Stochastic Optimization: Smooth Strongly Convex Witness

Concrete `N = 4, M = 2, τ = 2` intended-domain non-vacuity witness for
`Papers.arxiv_2105_12597.expected_globalCost_sub_le_strong_rate` on `EuclideanSpace ℝ (Fin 2)`
and `Measure.infinitePi`, with alternating disconnected matching graphs, distinct strongly convex
smooth local costs, and i.i.d. Rademacher coordinate perturbations, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_12597.exists_intended_domain_smoothStronglyConvex`
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

section SmoothStronglyConvexWitness

private def altMatchEven : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
      (1 / 2 : ℝ)
    else 0

private def altMatchOdd : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then
      (1 / 2 : ℝ)
    else 0

private def altMatchSeq (t : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  if Even t then altMatchEven else altMatchOdd

private lemma altMatchEven_ds : altMatchEven ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic]; refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [altMatchEven]
  · ext i; fin_cases i <;> norm_num [altMatchEven, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext j; fin_cases j <;> norm_num [altMatchEven, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma altMatchOdd_ds : altMatchOdd ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic]; refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [altMatchOdd]
  · ext i; fin_cases i <;> norm_num [altMatchOdd, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext j; fin_cases j <;> norm_num [altMatchOdd, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma altMatchSeq_periodic : Matrix.IsPeriodicStronglyConnected altMatchSeq 2 := by
  refine isPeriodicStronglyConnected_of_forall_Ico (by omega) fun t₀ ↦ ?_
  let G := Digraph.ofArcSet {(i, j) : Fin 4 × Fin 4 |
    ∃ t ∈ Finset.Ico t₀ (t₀ + 2), 0 < altMatchSeq t i j}
  have he : ∃ t ∈ Finset.Ico t₀ (t₀ + 2), Even t := by
    by_cases h : Even t₀
    · exact ⟨t₀, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, h⟩
    · refine ⟨t₀ + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact (Nat.not_even_iff_odd.mp h).add_one
  have ho : ∃ t ∈ Finset.Ico t₀ (t₀ + 2), ¬ Even t := by
    by_cases h : Even t₀
    · refine ⟨t₀ + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      intro he1; exact absurd (Nat.even_add_one.mp he1) (not_not.mpr h)
    · exact ⟨t₀, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, h⟩
  have hadj_e : ∀ i j : Fin 4, 0 < altMatchEven i j → G.Adj i j := fun i j hij ↦ by
    obtain ⟨t, ht, hte⟩ := he
    exact ⟨t, ht, by simpa [altMatchSeq, hte] using hij⟩
  have hadj_o : ∀ i j : Fin 4, 0 < altMatchOdd i j → G.Adj i j := fun i j hij ↦ by
    obtain ⟨t, ht, hto⟩ := ho
    exact ⟨t, ht, by simpa [altMatchSeq, hto] using hij⟩
  have h01 : G.Adj 0 1 := hadj_e 0 1 (by norm_num [altMatchEven])
  have h12 : G.Adj 1 2 := hadj_o 1 2 (by norm_num [altMatchOdd])
  have h23 : G.Adj 2 3 := hadj_e 2 3 (by norm_num [altMatchEven])
  have h30 : G.Adj 3 0 := hadj_o 3 0 (by norm_num [altMatchOdd])
  have h01' := Relation.ReflTransGen.single h01
  have h12' := Relation.ReflTransGen.single h12
  have h23' := Relation.ReflTransGen.single h23
  have h30' := Relation.ReflTransGen.single h30
  have h02 := h01'.trans h12'
  have h03 := h02.trans h23'
  have h13 := h12'.trans h23'
  have h10 := h13.trans h30'
  have h20 := h23'.trans h30'
  have h21 := h20.trans h01'
  have h31 := h30'.trans h01'
  have h32 := h31.trans h12'
  intro u v; fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h01'
  · exact h02
  · exact h03
  · exact h10
  · exact Relation.ReflTransGen.refl
  · exact h12'
  · exact h13
  · exact h20
  · exact h21
  · exact Relation.ReflTransGen.refl
  · exact h23'
  · exact h30'
  · exact h31
  · exact h32
  · exact Relation.ReflTransGen.refl

private noncomputable def radProb : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

private lemma radProb_isProbability : IsProbabilityMeasure radProb := by
  rw [isProbabilityMeasure_iff]
  simp only [radProb, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma rademacherProd_props :
    let _ := radProb_isProbability
    let μP : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ radProb)
    IsProbabilityMeasure μP ∧
      (∀ s : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω s)) ∧
      iIndepFun (fun s (ω : ℕ → ℝ) ↦ ω s) μP ∧
      (∀ s : ℕ, ∫ ω, ω s ∂μP = 0) ∧
      (∀ s : ℕ, ∫ ω, (ω s) ^ 2 ∂μP = 1) ∧
      (∀ s : ℕ, ∀ᵐ ω ∂μP, ω s = 1 ∨ ω s = -1) ∧
      (∀ g : ℝ → ℝ, Integrable g radProb →
        ∫ x, g x ∂radProb = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g (-1)) := by
  let _ : IsProbabilityMeasure radProb := radProb_isProbability
  intro _ μP
  have hμP_prob : IsProbabilityMeasure μP := by dsimp only [μP]; infer_instance
  have hm : ∀ s : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω s) := fun s ↦ measurable_pi_apply s
  have hind : iIndepFun (fun s (ω : ℕ → ℝ) ↦ ω s) μP :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ radProb)
  have hmp : ∀ s : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω s) μP radProb := fun s ↦
    ⟨hm s, MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ radProb) s⟩
  have hint_fn : ∀ (g : ℝ → ℝ),
      ∫ x, g x ∂radProb = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g (-1) := fun g ↦ by
    have hi₁ : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (a := (1 : ℝ)) eNorm_lt_top).smul_measure (by norm_num)
    have hi₂ : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (a := (-1 : ℝ)) eNorm_lt_top).smul_measure (by norm_num)
    dsimp only [radProb]
    rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]
    simp [smul_eq_mul]
  refine ⟨hμP_prob, hm, hind, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun g _ ↦ hint_fn g⟩
  · have hm' : AEMeasurable (fun ω : ℕ → ℝ ↦ ω s) μP := (hm s).aemeasurable
    rw [show (fun ω : ℕ → ℝ ↦ ω s) = fun ω ↦ id (ω s) from rfl,
      ← integral_map hm' aestronglyMeasurable_id, (hmp s).map_eq, hint_fn]
    norm_num
  · have hm' : AEMeasurable (fun ω : ℕ → ℝ ↦ ω s) μP := (hm s).aemeasurable
    have hg2 : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) radProb :=
      (continuous_id.pow 2).aestronglyMeasurable
    rw [← (hmp s).map_eq] at hg2
    rw [show (fun ω : ℕ → ℝ ↦ ω s ^ 2) = fun ω ↦ (fun x : ℝ ↦ x ^ 2) (ω s) from rfl,
      ← integral_map hm' hg2, (hmp s).map_eq, hint_fn]
    norm_num
  · have hrad_ae : ∀ᵐ x ∂radProb, x = (1 : ℝ) ∨ x = -1 := by
      rw [ae_iff]
      have hms : MeasurableSet {x : ℝ | ¬ (x = (1 : ℝ) ∨ x = -1)} :=
        ((isClosed_eq continuous_id continuous_const).union
          (isClosed_eq continuous_id continuous_const)).isOpen_compl.measurableSet
      simp only [radProb, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ hms]
      simp
    exact (hmp s).quasiMeasurePreserving.ae hrad_ae

private def radIndex (p : (Fin 4 × ℕ) × Fin 3) : ℕ :=
  (p.1.2 * 4 + p.1.1.val) * 3 + p.2.val

private lemma radIndex_injective : Function.Injective radIndex := by
  intro ⟨⟨i₁, s₁⟩, r₁⟩ ⟨⟨i₂, s₂⟩, r₂⟩ h
  have hr : r₁.val = r₂.val := by
    have hmod := congrArg (· % 3) h
    simpa [radIndex, Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt r₁.isLt,
      Nat.mod_eq_of_lt r₂.isLt] using hmod
  have h12 : s₁ * 4 + i₁.val = s₂ * 4 + i₂.val := by
    have hdiv := congrArg (· / 3) h
    simp only [radIndex] at hdiv
    rw [show (s₁ * 4 + i₁.val) * 3 + r₁.val = r₁.val + 3 * (s₁ * 4 + i₁.val) by ring,
      show (s₂ * 4 + i₂.val) * 3 + r₂.val = r₂.val + 3 * (s₂ * 4 + i₂.val) by ring,
      Nat.add_mul_div_left _ _ (by omega : 0 < 3),
      Nat.add_mul_div_left _ _ (by omega : 0 < 3),
      Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, zero_add, zero_add] at hdiv
    exact hdiv
  have hi : i₁.val = i₂.val := by
    have hmod := congrArg (· % 4) h12
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt i₁.isLt,
      Nat.mod_eq_of_lt i₂.isLt] using hmod
  have hs : s₁ = s₂ := by omega
  obtain rfl := Fin.ext hi
  obtain rfl := Fin.ext hr
  subst hs; rfl

private def witnessShift (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if i.val < 2 then WithLp.toLp 2 ![1 / 8, 0] else WithLp.toLp 2 ![-1 / 8, 0]

private lemma witnessShift_sum : ∑ i : Fin 4, witnessShift i = 0 := by
  rw [Fin.sum_univ_four]
  ext m; fin_cases m <;> simp [witnessShift]; ring

private lemma witnessShift_norm (i : Fin 4) : ‖witnessShift i‖ = 1 / 8 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  by_cases hi : i.val < 2
  · simp [witnessShift, hi]
  · simp only [witnessShift, hi, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show (-1 / 8 : ℝ) ^ 2 = (1 / 8 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

private noncomputable def witnessClamp (z : ℝ) : ℝ := max (-1 : ℝ) (min (1 : ℝ) z)

private lemma witnessClamp_abs_le (z : ℝ) : |witnessClamp z| ≤ 1 := by
  dsimp only [witnessClamp]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private def witnessF (θ_star : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun i θ z ↦
  (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫ + witnessClamp z

private def witnessNu (i : Fin 4) (s : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ω (radIndex ((i, s), 0)), ω (radIndex ((i, s), 1))]

private def witnessXi (i : Fin 4) (s : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω (radIndex ((i, s), 2))

private lemma witness_quad_props {L_val : ℝ} (hL1 : 1 ≤ L_val)
    (θ_star : EuclideanSpace ℝ (Fin 2)) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i θ ↦
      (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫
    (∀ i x, HasGradientAt (f i) ((x - θ_star) + witnessShift i) x) ∧
      (∀ i, ∀ x ∈ K, ∀ y ∈ K, ‖gradient (f i) x - gradient (f i) y‖ ≤ L_val * ‖x - y‖) ∧
      StrongConvexOn K 1 (globalCost f) ∧
      (∀ θ, globalCost f θ = (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2) := by
  intro K f
  have hgrad : ∀ i x, HasGradientAt (f i) ((x - θ_star) + witnessShift i) x := fun i x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun z ↦ z - θ_star)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const θ_star
    have hq := (hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)
    have hl : HasFDerivAt (fun z ↦ ⟪witnessShift i, z - θ_star⟫)
        ((InnerProductSpace.toDual ℝ _ (witnessShift i)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
      (InnerProductSpace.toDual ℝ _ (witnessShift i)).hasFDerivAt.comp x hsub
    have hsum := hq.add hl
    have hfn : (fun z ↦ (1 / 2 : ℝ) * ⟪z - θ_star, z - θ_star⟫ +
        ⟪witnessShift i, z - θ_star⟫) = f i := by
      ext z; dsimp only [f]; rw [real_inner_self_eq_norm_sq]
    change HasFDerivAt _ _ x at hsum
    rw [show (fun y ↦ 1 / 2 * ⟪y - θ_star, y - θ_star⟫) +
        (fun z ↦ ⟪witnessShift i, z - θ_star⟫) = f i from hfn] at hsum
    convert hsum using 1; ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, map_add, smul_eq_mul]
    rw [real_inner_comm v (x - θ_star), real_inner_comm v (witnessShift i)]; ring
  have hglob : ∀ θ, globalCost f θ = (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 := fun θ ↦ by
    rw [globalCost_apply]
    simp only [f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum_zero : ∑ x : Fin 4, ⟪witnessShift x, θ - θ_star⟫ = 0 := by
      rw [← sum_inner, witnessShift_sum, inner_zero_left]
    rw [hsum_zero, add_zero]
    ring
  refine ⟨hgrad, fun i x _ y _ ↦ ?_, ?_, hglob⟩
  · rw [(hgrad i x).gradient, (hgrad i y).gradient]
    rw [show ((x - θ_star) + witnessShift i) - ((y - θ_star) + witnessShift i) = x - y by
        rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]]
    exact le_mul_of_one_le_left (norm_nonneg _) hL1
  · rw [strongConvexOn_iff_convex]
    have hfn : (fun θ ↦ globalCost f θ - (1 / 2 : ℝ) * ‖θ‖ ^ 2) =
        fun θ ↦ -⟪θ_star, θ⟫ + (1 / 2 : ℝ) * ‖θ_star‖ ^ 2 := by
      ext θ; rw [hglob θ, norm_sub_sq_real, real_inner_comm θ θ_star]; ring
    rw [hfn]; refine ⟨convex_closedBall 0 2, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    linear_combination ((1 / 2 : ℝ) * ‖θ_star‖ ^ 2) * hab.symm

private lemma witnessF_measurable (θ_star : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    Measurable (Function.uncurry (witnessF θ_star i)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (1 / 2 : ℝ) * ‖p.1 - θ_star‖ ^ 2) :=
    (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2)).measurable
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ⟪witnessShift i, p.1 - θ_star⟫) :=
    (continuous_const.inner (continuous_fst.sub continuous_const)).measurable
  have h3 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ witnessClamp p.2) :=
    (continuous_const.max (continuous_const.min continuous_snd)).measurable
  exact (h1.add h2).add h3

private lemma witnessF_abs_le (θ_star : EuclideanSpace ℝ (Fin 2)) (hθs : ‖θ_star‖ ≤ 1)
    (i : Fin 4) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ Metric.closedBall 0 2) (z : ℝ) :
    |witnessF θ_star i θ z| ≤ 9 := by
  have hθ2 : ‖θ‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  have hdiff : ‖θ - θ_star‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have hinner : |⟪witnessShift i, θ - θ_star⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      (by rw [witnessShift_norm i]; linarith [norm_nonneg (θ - θ_star)])
  have hclamp : |witnessClamp z| ≤ 1 := witnessClamp_abs_le z
  dsimp only [witnessF]
  have hq : (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 ≤ 9 / 2 := by nlinarith [norm_nonneg (θ - θ_star)]
  have hq0 : 0 ≤ (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 := by positivity
  have htri1 : |(1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫| ≤ 9 / 2 + 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hq0]
    linarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma witness_expectedLocalCost_eq (θ_star : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    let _ := radProb_isProbability
    expectedLocalCost (witnessF θ_star) (fun _ ↦ radProb) i = fun θ ↦
      (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫ := by
  let _ : IsProbabilityMeasure radProb := radProb_isProbability
  obtain ⟨_, _, _, _, _, _, hrad_int⟩ := rademacherProd_props
  ext θ; rw [expectedLocalCost_apply]
  have hm_clamp : Measurable witnessClamp :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hclamp_int : Integrable witnessClamp radProb :=
    Integrable.of_bound hm_clamp.aestronglyMeasurable 1
      (Eventually.of_forall witnessClamp_abs_le)
  have hclamp_mean : ∫ z, witnessClamp z ∂radProb = 0 := by
    rw [hrad_int witnessClamp hclamp_int]; dsimp only [witnessClamp]; norm_num
  change ∫ z, ((1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 +
      ⟪witnessShift i, θ - θ_star⟫ + witnessClamp z) ∂radProb = _
  rw [integral_add (integrable_const _) hclamp_int, integral_const, probReal_univ, one_smul,
    hclamp_mean, add_zero]

private lemma witnessNu_measurable (i : Fin 4) (s : ℕ) : Measurable (witnessNu i s) := by
  have hm_coord : ∀ k : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω k) := measurable_pi_apply
  have hlp : Measurable (fun ω : ℕ → ℝ ↦
      (fun k : Fin 2 ↦ if k = 0 then ω (radIndex ((i, s), 0))
        else ω (radIndex ((i, s), 1)))) :=
    Measurable.of_eval fun k ↦ by fin_cases k <;> exact hm_coord _
  have heq : witnessNu i s = fun ω ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
      if k = 0 then ω (radIndex ((i, s), 0)) else ω (radIndex ((i, s), 1))) := by
    ext ω k; fin_cases k <;> simp [witnessNu]
  rw [heq]
  exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp hlp

private lemma witness_prob_laws :
    let _ := radProb_isProbability
    let μP : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ radProb)
    iIndepFun (fun p : Fin 4 × ℕ ↦ fun ω ↦ (witnessNu p.1 p.2 ω, witnessXi p.1 p.2 ω)) μP ∧
      (∀ (i : Fin 4) (s : ℕ), 1 ≤ s → IndepFun (witnessNu i s) (witnessXi i s) μP) ∧
      (∀ (i : Fin 4) (s : ℕ), 1 ≤ s → μP.map (witnessXi i s) = radProb) ∧
      (∀ (i : Fin 4) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, witnessNu i s ω ∈ perturbationBox 2 1) ∧
      (∀ (i : Fin 4) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (witnessNu i s)) = 0) ∧
      (∀ (i : Fin 4) (s : ℕ), 1 ≤ s →
        ∀ m p : Fin 2, ∫ v, v m * v p ∂(μP.map (witnessNu i s)) = if m = p then 1 else 0) := by
  let _ : IsProbabilityMeasure radProb := radProb_isProbability
  intro _ μP
  obtain ⟨_, hm_coord, hind_coord, hrad_mean, hrad_sq, hrad_ae, _⟩ := rademacherProd_props
  have hind_all : iIndepFun (fun q : (Fin 4 × ℕ) × Fin 3 ↦ fun ω : ℕ → ℝ ↦ ω (radIndex q)) μP :=
    hind_coord.precomp radIndex_injective
  have hind_step : iIndepFun
      (fun p : Fin 4 × ℕ ↦ fun ω ↦ (witnessNu p.1 p.2 ω, witnessXi p.1 p.2 ω)) μP := by
    let hstep_meas : ∀ p : Fin 4 × ℕ,
        Measurable (fun ω : ℕ → ℝ ↦ (witnessNu p.1 p.2 ω, witnessXi p.1 p.2 ω)) := fun p ↦
      (witnessNu_measurable p.1 p.2).prodMk (hm_coord _)
    have hmap_all : μP.map (fun ω (q : (Fin 4 × ℕ) × Fin 3) ↦ ω (radIndex q)) =
        Measure.infinitePi (fun _ : (Fin 4 × ℕ) × Fin 3 ↦ radProb) :=
      Measure.map_infinitePi_infinitePi_of_inj radIndex_injective
    let φ : (Fin 4 × ℕ) → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun _ x ↦ (WithLp.toLp 2 ![x 0, x 1], x 2)
    have hφ : ∀ p : Fin 4 × ℕ, Measurable (φ p) := fun _ ↦ by
      refine Measurable.prodMk ?_ (measurable_pi_apply 2)
      have hlp : Measurable (fun x : Fin 3 → ℝ ↦
          (fun k : Fin 2 ↦ if k = 0 then x 0 else x 1)) :=
        Measurable.of_eval fun k ↦ by fin_cases k <;> exact measurable_pi_apply _
      have heq : (fun x : Fin 3 → ℝ ↦ WithLp.toLp 2 ![x 0, x 1]) =
          fun x ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then x 0 else x 1) := by
        ext x k; fin_cases k <;> simp
      rw [heq]
      exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp hlp
    have hcomp_eq : (fun ω (p : Fin 4 × ℕ) ↦ (witnessNu p.1 p.2 ω, witnessXi p.1 p.2 ω)) =
        (fun f p ↦ φ p (f p)) ∘ (MeasurableEquiv.curry (Fin 4 × ℕ) (Fin 3) ℝ) ∘
          (fun ω q ↦ ω (radIndex q)) := by
      ext ω p <;> rfl
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hstep_meas, hcomp_eq]
    have hcurry_meas : Measurable
        (MeasurableEquiv.curry (Fin 4 × ℕ) (Fin 3) ℝ) :=
      (MeasurableEquiv.curry (Fin 4 × ℕ) (Fin 3) ℝ).measurable
    have hall_meas : Measurable (fun (ω : ℕ → ℝ) (q : (Fin 4 × ℕ) × Fin 3) ↦
        ω (radIndex q)) := measurable_pi_iff.mpr fun _ ↦ hm_coord _
    have hphi_meas : Measurable (fun (f : (Fin 4 × ℕ) → Fin 3 → ℝ) p ↦ φ p (f p)) :=
      measurable_pi_iff.mpr fun p ↦ (hφ p).comp (measurable_pi_apply p)
    rw [← Measure.map_map hphi_meas (hcurry_meas.comp hall_meas),
      ← Measure.map_map hcurry_meas hall_meas, hmap_all,
      show Measure.infinitePi (fun _ : (Fin 4 × ℕ) × Fin 3 ↦ radProb) =
          Measure.infinitePi (fun p : (Fin 4 × ℕ) × Fin 3 ↦ (fun _ _ ↦ radProb) p.1 p.2) from rfl,
      Measure.infinitePi_map_curry (μ := fun _ _ ↦ radProb), Measure.infinitePi_map_pi _ hφ]
    refine congrArg Measure.infinitePi (funext fun p ↦ ?_)
    have hπp : Measure.map (fun ω ↦ (witnessNu p.1 p.2 ω, witnessXi p.1 p.2 ω)) μP =
        Measure.map (φ p)
          (Measure.map (fun ω (k : Fin 3) ↦ ω (radIndex (p, k))) μP) := by
      rw [Measure.map_map (hφ p) (measurable_pi_iff.mpr fun _ ↦ hm_coord _)]
      refine congrArg (fun f ↦ Measure.map f μP) (funext fun ω ↦ ?_)
      simp [φ, witnessNu, witnessXi]
    have hmap_k : Measure.map (fun ω (k : Fin 3) ↦ ω (radIndex (p, k))) μP =
        Measure.infinitePi (fun _ : Fin 3 ↦ radProb) := by
      refine Measure.map_infinitePi_infinitePi_of_inj (f := fun k : Fin 3 ↦ radIndex (p, k)) ?_
      intro k₁ k₂ hk
      exact (Prod.ext_iff.mp (radIndex_injective hk)).2
    rw [hπp, hmap_k]
  have hind_νξ : ∀ (i : Fin 4) (s : ℕ), 1 ≤ s →
      IndepFun (witnessNu i s) (witnessXi i s) μP := fun i s _ ↦ by
    have h01 : IndepFun
        (fun ω : ℕ → ℝ ↦ (ω (radIndex ((i, s), 0)), ω (radIndex ((i, s), 1))))
        (witnessXi i s) μP := by
      let S₁ : Finset ((Fin 4 × ℕ) × Fin 3) := {((i, s), 0), ((i, s), 1)}
      let S₂ : Finset ((Fin 4 × ℕ) × Fin 3) := {((i, s), 2)}
      have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
      have hf1 : Measurable (fun f : S₁ → ℝ ↦
          (f ⟨((i, s), 0), by simp [S₁]⟩, f ⟨((i, s), 1), by simp [S₁]⟩)) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hf2 : Measurable (fun f : S₂ → ℝ ↦ f ⟨((i, s), 2), by simp [S₂]⟩) :=
        measurable_pi_apply _
      have hi := (hind_all.indepFun_finset S₁ S₂ hdisj (fun _ ↦ hm_coord _)).comp hf1 hf2
      refine hi.congr (Eventually.of_forall fun ω ↦ rfl) (Eventually.of_forall fun ω ↦ rfl)
    let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
    have hψ : Measurable ψ := by
      have hlp : Measurable (fun z : ℝ × ℝ ↦ (fun k : Fin 2 ↦ if k = 0 then z.1 else z.2)) :=
        Measurable.of_eval fun k ↦ by
          fin_cases k
          · exact measurable_fst
          · exact measurable_snd
      have heq : ψ = fun z ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then z.1 else z.2) := by
        ext z k; fin_cases k <;> simp [ψ]
      rw [heq]
      exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp hlp
    exact (h01.comp hψ measurable_id).congr
      (Eventually.of_forall fun ω ↦ by ext k; fin_cases k <;> simp [ψ, witnessNu])
      (Eventually.of_forall fun _ ↦ rfl)
  have hξ_law : ∀ (i : Fin 4) (s : ℕ), 1 ≤ s → μP.map (witnessXi i s) = radProb := fun i s _ ↦
    MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ radProb) (radIndex ((i, s), 2))
  have hν_ae_rad : ∀ (i : Fin 4) (s : ℕ), ∀ᵐ ω ∂μP,
      (ω (radIndex ((i, s), 0)) = 1 ∨ ω (radIndex ((i, s), 0)) = -1) ∧
      (ω (radIndex ((i, s), 1)) = 1 ∨ ω (radIndex ((i, s), 1)) = -1) := fun i s ↦
    (hrad_ae (radIndex ((i, s), 0))).and (hrad_ae (radIndex ((i, s), 1)))
  have hν_box : ∀ (i : Fin 4) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP,
      witnessNu i s ω ∈ perturbationBox 2 1 :=
    fun i s _ ↦ (hν_ae_rad i s).mono fun ω ⟨h0, h1⟩ ↦ by
      rw [mem_perturbationBox_iff]; intro m; fin_cases m
      · rcases h0 with h | h <;> simp [witnessNu, h]
      · rcases h1 with h | h <;> simp [witnessNu, h]
  have hν_coord_indep : ∀ (i : Fin 4) (s : ℕ),
      IndepFun (fun ω : ℕ → ℝ ↦ ω (radIndex ((i, s), 0)))
        (fun ω : ℕ → ℝ ↦ ω (radIndex ((i, s), 1))) μP := fun i s ↦ by
    have hne : ((i, s), (0 : Fin 3)) ≠ ((i, s), (1 : Fin 3)) := by simp
    exact hind_all.indepFun hne
  refine ⟨hind_step, hind_νξ, hξ_law, hν_box, fun i s _ ↦ ?_, fun i s _ m p ↦ ?_⟩
  · have hmν : AEMeasurable (witnessNu i s) μP := (witnessNu_measurable i s).aemeasurable
    rw [show (∫ v, v ∂(μP.map (witnessNu i s))) = ∫ v, id v ∂(μP.map (witnessNu i s)) from rfl,
      integral_map hmν aestronglyMeasurable_id]
    ext m
    have hint_v : Integrable (witnessNu i s) μP := Integrable.of_bound
      (witnessNu_measurable i s).aestronglyMeasurable (Real.sqrt 2 * 1)
      ((hν_ae_rad i s).mono fun ω ⟨h0, h1⟩ ↦ by
        have hbox : witnessNu i s ω ∈ perturbationBox 2 1 := by
          rw [mem_perturbationBox_iff]; intro k; fin_cases k <;>
            [rcases h0 with h | h; rcases h1 with h | h] <;> simp [witnessNu, h]
        exact norm_le_sqrt_mul_of_mem_perturbationBox zero_le_one hbox)
    have hproj_int := (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm hint_v
    change (∫ x, witnessNu i s x ∂μP) m = 0
    rw [show (∫ x, witnessNu i s x ∂μP) m =
        (EuclideanSpace.proj (𝕜 := ℝ) m) (∫ x, witnessNu i s x ∂μP) from rfl, ← hproj_int]
    have hcomp_eq : (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) m) (witnessNu i s ω)) = fun ω ↦
        if m = 0 then ω (radIndex ((i, s), 0)) else ω (radIndex ((i, s), 1)) := by
      ext ω; fin_cases m <;> simp [witnessNu]
    rw [hcomp_eq]
    fin_cases m
    · exact hrad_mean (radIndex ((i, s), 0))
    · exact hrad_mean (radIndex ((i, s), 1))
  · have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v m * v p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) p).continuous
    rw [integral_map (witnessNu_measurable i s).aemeasurable hcont.aestronglyMeasurable]
    have h0m : AEStronglyMeasurable (fun ω : ℕ → ℝ ↦ ω (radIndex ((i, s), 0))) μP :=
      (hm_coord _).aestronglyMeasurable
    have h1m : AEStronglyMeasurable (fun ω : ℕ → ℝ ↦ ω (radIndex ((i, s), 1))) μP :=
      (hm_coord _).aestronglyMeasurable
    fin_cases m <;> fin_cases p <;> simp only [witnessNu]
    · simpa [sq] using hrad_sq (radIndex ((i, s), 0))
    · have hind01 := (hν_coord_indep i s).integral_fun_mul_eq_mul_integral h0m h1m
      rw [show (fun x : ℕ → ℝ ↦ ![x (radIndex ((i, s), 0)),
            x (radIndex ((i, s), 1))] ⟨0, by omega⟩ *
          ![x (radIndex ((i, s), 0)), x (radIndex ((i, s), 1))] ⟨1, by omega⟩) =
            fun x ↦ x (radIndex ((i, s), 0)) * x (radIndex ((i, s), 1)) by ext x; rfl,
        hind01, hrad_mean _, hrad_mean _, mul_zero]
      simp
    · have hind10 := (hν_coord_indep i s).symm.integral_fun_mul_eq_mul_integral h1m h0m
      rw [show (fun x : ℕ → ℝ ↦ ![x (radIndex ((i, s), 0)),
            x (radIndex ((i, s), 1))] ⟨1, by omega⟩ *
          ![x (radIndex ((i, s), 0)), x (radIndex ((i, s), 1))] ⟨0, by omega⟩) =
            fun x ↦ x (radIndex ((i, s), 1)) * x (radIndex ((i, s), 0)) by ext x; rfl,
        hind10, hrad_mean _, hrad_mean _, mul_zero]
      simp
    · simpa [sq] using hrad_sq (radIndex ((i, s), 1))

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`expected_globalCost_sub_le_strong_rate` (`arxiv_siam.tex`, Theorem 4 `\label{thm:result_strong}`,
Eq. (9)): exhibits `N = 4` nodes, dimension `M = 2`, period `τ = 2` with alternating disconnected
matching matrices (self-loop and partner weight `1 / 2`), closed ball `K = closedBall 0 2`,
distinct smooth local costs with non-zero eroded-interior minimizer `θ_star = (1 / 4, -1 / 4)`,
and i.i.d. Rademacher queries and perturbations via `Measure.infinitePi` satisfying all theorem
hypotheses jointly. -/
theorem exists_intended_domain_smoothStronglyConvex :
    ∃ (N τ M : ℕ) (Ω Ξ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
      (μP : Measure Ω) (_ : IsProbabilityMeasure μP) (a V C R μ : ℝ)
      (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (K : Set (EuclideanSpace ℝ (Fin M)))
      (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ) (μξ : Fin N → Measure Ξ) (L : Fin N → ℝ)
      (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)) (ξ : Fin N → ℕ → Ω → Ξ)
      (θ_star : EuclideanSpace ℝ (Fin M)) (α β : ℕ → ℝ),
      2 ≤ N ∧ 1 ≤ M ∧ 0 < a ∧ (∀ s, A s ∈ doublyStochastic ℝ (Fin N)) ∧
        (∀ s (i : Fin N), 0 < A s i i) ∧
        (∀ s (i j : Fin N), 0 < A s i j → a ≤ A s i j) ∧
        Matrix.IsPeriodicStronglyConnected A τ ∧ IsClosed K ∧ Convex ℝ K ∧
        (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V
          ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
            strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)) ∧
        (∀ x ∈ K, ‖x‖ ≤ R) ∧ (∀ i : Fin N, Measurable (Function.uncurry (F i))) ∧
        (∀ (i : Fin N), ∀ θ ∈ K, ∀ z : Ξ, |F i θ z| ≤ C) ∧
        (∀ (i : Fin N) (s : ℕ), Measurable (ν i s)) ∧
        (∀ (i : Fin N) (s : ℕ), Measurable (ξ i s)) ∧
        iIndepFun (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μP ∧
        (∀ (i : Fin N) (s : ℕ), 1 ≤ s → IndepFun (ν i s) (ξ i s) μP) ∧
        (∀ (i : Fin N) (s : ℕ), 1 ≤ s → μP.map (ξ i s) = μξ i) ∧
        (∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∀ᵐ ω ∂μP, ν i s ω ∈ perturbationBox M V) ∧
        (∀ (i : Fin N) (s : ℕ), 1 ≤ s → ∫ v, v ∂(μP.map (ν i s)) = 0) ∧
        (∀ (i : Fin N) (s : ℕ), 1 ≤ s →
          ∀ m p : Fin M, ∫ v, v m * v p ∂(μP.map (ν i s)) = if m = p then 1 else 0) ∧
        0 < μ ∧
        0 < (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
          strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4) ∧
        StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)) ∧
        (∀ (i : Fin N), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z) ∧
        (∀ (i : Fin N), ∀ x ∈ K, ∀ y ∈ K,
          ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
            L i * ‖x - y‖) ∧
        θ_star ∈ erodedSet K V
          ((6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
            strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4)) ∧
        IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star ∧
        (∀ s, 1 ≤ s → α s = (3 / μ) * (s : ℝ) ^ (-1 : ℝ)) ∧
        (∀ s, 1 ≤ s → β s = (6 * strongLambda1 N M V (avgSmoothness L) ^ (-2 : ℝ) *
          strongLambda3 N τ M a V C) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ (-(1 : ℝ) / 4)) ∧
        (∀ T : ℕ, 1 ≤ T →
          let L_avg := avgSmoothness L
          let l1 := strongLambda1 N M V L_avg
          let l2 := strongLambda2 N τ M a V C L_avg
          let l3 := strongLambda3 N τ M a V C
          let Ψs := strongPsiStar N τ M a V C L_avg R μ
          let θ := dzoscoBoxIter K V A F α β ν ξ
          ∫ ω, (globalCost (expectedLocalCost F μξ) (timeNodeAvg θ T ω) -
              globalCost (expectedLocalCost F μξ) θ_star) ∂μP ≤
            (L_avg / (N : ℝ)) * Ψs * l1 ^ 2 *
              (1 / Real.sqrt T +
                (l2 / (μ * Real.sqrt (6 * l3))) * (Real.log T / (T : ℝ)) +
                (l2 / (μ * Real.sqrt (6 * l3)) + l2 ^ 2 / (4 * μ ^ 2 * l3)) *
                  (1 / (T : ℝ)))) := by
  let _ : IsProbabilityMeasure radProb := radProb_isProbability
  let μP : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ radProb)
  obtain ⟨hμP_prob, hm_coord, _, _, _, _, _⟩ := rademacherProd_props
  obtain ⟨hind_step, hind_νξ, hξ_law, hν_box, hν_mean, hν_cov⟩ := witness_prob_laws
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let θ_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, -1 / 4]
  let V : ℝ := 1
  let R : ℝ := 2
  let a : ℝ := 1 / 2
  let C : ℝ := 9
  let μ : ℝ := 1
  let l3_val := strongLambda3 4 2 2 a V C
  have hl3_pos : 0 < l3_val := by
    dsimp only [l3_val]; rw [strongLambda3_def]
    have hτ : 1 ≤ (2 : ℕ) := by omega
    have hρ := nedicRho_pos (by omega : 2 ≤ 4) hτ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hη_lt := nedicEta_lt_one (by omega : 2 ≤ 4) hτ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hfrac : 0 < (10 - 7 * nedicEta 4 2 a) / (4 * (1 - nedicEta 4 2 a) ^ 2) :=
      div_pos (by linarith) (by positivity)
    have hk : 0 < (2 : ℝ) ^ ((7 : ℝ) / 4) + (4 : ℝ) * nedicRho 4 2 a *
        ((10 - 7 * nedicEta 4 2 a) / (4 * (1 - nedicEta 4 2 a) ^ 2)) :=
      add_pos (Real.rpow_pos_of_pos two_pos _) (mul_pos (mul_pos (by norm_num) hρ) hfrac)
    positivity
  let L_val : ℝ := 1 + 4 * Real.sqrt (6 * l3_val)
  have hL1 : 1 ≤ L_val := by
    have : 0 ≤ 4 * Real.sqrt (6 * l3_val) := by positivity
    dsimp only [L_val]; linarith
  let L : Fin 4 → ℝ := fun _ ↦ L_val
  have hL_avg : avgSmoothness L = L_val := by
    rw [avgSmoothness_def]; simp [L, Finset.sum_const, nsmul_eq_mul]
  let l1_val := strongLambda1 4 2 V (avgSmoothness L)
  have hl1_pos : 0 < l1_val := by
    dsimp only [l1_val]; rw [hL_avg, strongLambda1_def]; positivity
  let β₀ := (6 * l1_val ^ (-2 : ℝ) * l3_val) ^ ((1 : ℝ) / 4)
  have hβ₀_pos : 0 < β₀ := Real.rpow_pos_of_pos (by positivity) _
  have hβ₀_le : β₀ ≤ 1 / 4 := by
    have hl1_eq : l1_val ^ (-2 : ℝ) = (l1_val ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl1_pos.le, Real.rpow_natCast]
    have hβ₀_pow4 : β₀ ^ 4 = 6 * l3_val / l1_val ^ 2 := by
      dsimp only [β₀]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
      rw [show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one, hl1_eq]; ring
    have hl1_eq2 : l1_val ^ 2 = 32 * L_val ^ 2 := by
      dsimp only [l1_val]; rw [hL_avg, strongLambda1_def, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    have hL_lb : 4 * Real.sqrt (6 * l3_val) ≤ L_val := by dsimp only [L_val]; linarith
    have hnum_le : 6 * l3_val ≤ L_val ^ 2 / 16 := by
      have hsq := pow_le_pow_left₀ (by positivity) hL_lb 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hβ4_le : β₀ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by
      rw [hβ₀_pow4, hl1_eq2, div_le_iff₀ (by positivity)]
      have hL2 : 1 ≤ L_val ^ 2 := one_le_pow₀ hL1
      linarith
    exact (pow_le_pow_iff_left₀ hβ₀_pos.le (by norm_num) (by norm_num : 4 ≠ 0)).mp hβ4_le
  let F := witnessF θ_star
  let μξ : Fin 4 → Measure ℝ := fun _ ↦ radProb
  let ν := witnessNu
  let ξ := witnessXi
  let α : ℕ → ℝ := fun s ↦ (3 / μ) * (s : ℝ) ^ (-1 : ℝ)
  let β : ℕ → ℝ := fun s ↦ β₀ * (s : ℝ) ^ (-(1 : ℝ) / 4)
  obtain ⟨hgrad_f, hsmooth_f, hsc_f, hglob_f⟩ := witness_quad_props hL1 θ_star
  have hθ_star_norm : ‖θ_star‖ = Real.sqrt (1 / 8) := by
    rw [← Real.sqrt_sq (norm_nonneg θ_star), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [θ_star]; norm_num
  have hθ_star_norm_le : ‖θ_star‖ ≤ 1 := by
    rw [hθ_star_norm, Real.sqrt_le_iff]; norm_num
  have hmem_eroded : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → x ∈ erodedSet K V β₀ := by
    intro x hx
    rw [mem_erodedSet_iff]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; linarith
    · have hv_norm : ‖v‖ ≤ Real.sqrt 2 * 1 := by
        simpa [V] using norm_le_sqrt_mul_of_mem_perturbationBox zero_le_one hv
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have htri : ‖x + β₀ • v‖ ≤ ‖x‖ + β₀ * ‖v‖ := by
        simpa [norm_smul, Real.norm_of_nonneg hβ₀_pos.le] using norm_add_le x (β₀ • v)
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg v]
  have hexp_eq : ∀ i : Fin 4, expectedLocalCost F μξ i = fun θ ↦
      (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫ :=
    witness_expectedLocalCost_eq θ_star
  have hf_strong : StrongConvexOn K μ (globalCost (expectedLocalCost F μξ)) := by
    have hfun : expectedLocalCost F μξ =
        fun i θ ↦ (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫ :=
      funext hexp_eq
    simpa only [hfun] using hsc_f
  have hf_diff : ∀ (i : Fin 4), ∀ z ∈ K, DifferentiableAt ℝ (expectedLocalCost F μξ i) z :=
    fun i z _ ↦ by rw [hexp_eq i]; exact (hgrad_f i z).differentiableAt
  have hf_smooth : ∀ (i : Fin 4), ∀ x ∈ K, ∀ y ∈ K,
      ‖gradient (expectedLocalCost F μξ i) x - gradient (expectedLocalCost F μξ i) y‖ ≤
        L i * ‖x - y‖ := fun i x hx y hy ↦ by
    rw [hexp_eq i]; exact hsmooth_f i x hx y hy
  have hmin : IsMinOn (globalCost (expectedLocalCost F μξ)) K θ_star := by
    intro θ _
    have hfun : expectedLocalCost F μξ =
        fun i θ ↦ (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 + ⟪witnessShift i, θ - θ_star⟫ :=
      funext hexp_eq
    have hg : globalCost (expectedLocalCost F μξ) θ = (1 / 2 : ℝ) * ‖θ - θ_star‖ ^ 2 := by
      rw [hfun]; exact hglob_f θ
    have hg0 : globalCost (expectedLocalCost F μξ) θ_star = 0 := by
      rw [hfun, hglob_f θ_star, sub_self, norm_zero]; norm_num
    change globalCost (expectedLocalCost F μξ) θ_star ≤ globalCost (expectedLocalCost F μξ) θ
    rw [hg0, hg]; positivity
  have hA_ds : ∀ s, altMatchSeq s ∈ doublyStochastic ℝ (Fin 4) := fun s ↦ by
    by_cases h : Even s <;> simp [altMatchSeq, h, altMatchEven_ds, altMatchOdd_ds]
  have hA_diag : ∀ s (i : Fin 4), 0 < altMatchSeq s i i := fun s i ↦ by
    by_cases h : Even s <;> simp [altMatchSeq, h, altMatchEven, altMatchOdd]
  have hA_lb : ∀ s (i j : Fin 4), 0 < altMatchSeq s i j → a ≤ altMatchSeq s i j :=
    fun s i j hpos ↦ by
      by_cases h : Even s
      · simp only [altMatchSeq, h, ↓reduceIte, altMatchEven, Matrix.of_apply] at hpos ⊢
        split_ifs at hpos ⊢ with hp
        · norm_num [a]
        · linarith
      · simp only [altMatchSeq, h, ↓reduceIte, altMatchOdd, Matrix.of_apply] at hpos ⊢
        split_ifs at hpos ⊢ with hp
        · norm_num [a]
        · linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ erodedSet K V β₀ :=
    hmem_eroded 0 (by simp)
  have hθ_star_mem : θ_star ∈ erodedSet K V β₀ := hmem_eroded θ_star hθ_star_norm_le
  have hK_bdd : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
    simpa only [K, R, Metric.mem_closedBall, dist_zero_right] using hx
  refine ⟨4, 2, 2, ℕ → ℝ, ℝ, inferInstance, inferInstance, μP, hμP_prob, a, V, C, R, μ,
    altMatchSeq, K, F, μξ, L, ν, ξ, θ_star, α, β,
    by omega, by omega, by norm_num [a], hA_ds, hA_diag, hA_lb, altMatchSeq_periodic,
    Metric.isClosed_closedBall, convex_closedBall 0 2, h0_mem, hK_bdd,
    witnessF_measurable θ_star, fun i θ hθ z ↦ witnessF_abs_le θ_star hθ_star_norm_le i hθ z,
    witnessNu_measurable, fun _ _ ↦ hm_coord _, hind_step, hind_νξ, hξ_law, hν_box, hν_mean,
    hν_cov, by norm_num [μ], hβ₀_pos, hf_strong, hf_diff, hf_smooth, hθ_star_mem, hmin,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun T hT ↦ ?_⟩
  exact expected_globalCost_sub_le_strong_rate (μP := μP) (by omega) (by omega) hT
    (by norm_num [a]) hA_ds hA_diag hA_lb altMatchSeq_periodic Metric.isClosed_closedBall
    (convex_closedBall 0 2) h0_mem hK_bdd (witnessF_measurable θ_star)
    (fun i θ hθ z ↦ witnessF_abs_le θ_star hθ_star_norm_le i hθ z) witnessNu_measurable
    (fun _ _ ↦ hm_coord _) hind_step hind_νξ hξ_law hν_box hν_mean hν_cov (by norm_num [μ])
    hβ₀_pos hf_strong hf_diff hf_smooth hθ_star_mem hmin (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end SmoothStronglyConvexWitness

end Papers.arxiv_2105_12597
