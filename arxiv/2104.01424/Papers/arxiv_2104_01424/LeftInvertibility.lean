module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Belabbas Madani, Zohra Bendaoud,
   "Exponential stability of c0-semigroup via Lyapunov inequality in Banach space",
   arXiv:2104.01424, https://arxiv.org/abs/2104.01424. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.LeftInvertible
public import Papers.arxiv_2104_01424.LyapunovStability

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Left Invertibility of `C₀`-Semigroups and Strong Positivity of Lyapunov Solutions

This module formalizes Section 4 (`Left invertibility`, Definition 5, Propositions
`\label{left-invert1}` and `\label{left-invrt2}`, and Theorem 8) of Belabbas Madani and Zohra
Bendaoud, *Exponential stability of C0-Semigroup via Lyapunov inequality in Banach space*
(`arXiv:2104.01424`):

1. **Left-invertibility characterizations (Definition 5, Propositions `\label{left-invert1}` and
   `\label{left-invrt2}`)**:
   Re-exported in `namespace Papers.arxiv_2104_01424` from
   `PaperLib.Analysis.Semigroups.LeftInvertible` (`isLeftInvertible_iff_exists_pos_lower_bound`,
   `isLeftInvertible_iff_exists_exp_lower_bound`).
2. **Orbit energy lower bound by `⟨Q x, x⟩` for every `Q ∈ L_A` (lines 226–232)**:
   For any `Q ∈ lyapunovSolutionSet S` (or `complexLyapunovSolutionSet S hS`) and every `x : X`,
   `∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ RCLike.re (Q x x)`
   (`setIntegral_Ioi_norm_sq_le_of_mem_lyapunovSolutionSet`,
   `setIntegral_Ioi_norm_sq_le_of_mem_complexLyapunovSolutionSet`).
3. **Theorem 8 (`1. ⇒ 2.`, arbitrary Banach space)**:
   If `S.IsLeftInvertible`, then every `Q ∈ lyapunovSolutionSet S` (and every
   `Q ∈ complexLyapunovSolutionSet S hS`) is strongly positive (`IsStronglyPositiveOp Q`,
   `isStronglyPositiveOp_of_mem_lyapunovSolutionSet_of_isLeftInvertible`,
   `isStronglyPositiveOp_of_mem_complexLyapunovSolutionSet_of_isLeftInvertible`).
4. **Theorem 8 (`2. ⇒ 1.` & full equivalence on Hilbert-isomorphic Banach spaces)**:
   On a real or complex Banach space `X` topologically isomorphic to a Hilbert space, if `S` is
   uniformly exponentially stable, then `S.IsLeftInvertible` holds if and only if every element in
   `L_A` is strongly positive (`isLeftInvertible_of_forall_lyapunovSolution_stronglyPositive`,
   `isLeftInvertible_iff_forall_lyapunovSolution_stronglyPositive`,
   `isLeftInvertible_of_forall_complexLyapunovSolution_stronglyPositive`,
   `isLeftInvertible_iff_forall_complexLyapunovSolution_stronglyPositive`).
5. **Infinite-dimensional Hilbert-space separation witnesses on `ℓ²(ℕ)`**:
   Concrete realizations of both branches of Theorem 8 on `lp (fun _ : ℕ ↦ ℝ) 2`: the constant
   multiplier semigroup (`m n = 1`, where every `Q ∈ L_A` is strongly positive) and the unbounded
   multiplier semigroup (`m n = n + 1`, where `L_A` is nonempty yet contains a non-strongly-positive
   element).
-/

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2104_01424

section Characterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Proposition `\label{left-invert1}`**: a `C₀`-semigroup `S` is left-invertible if and only if
there exist `t₀ > 0` and `m₀ > 0` such that `m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖` for all `x : X`. -/
theorem leftInvertible_iff_exists_pos_lower_bound (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible ↔
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x : X, m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖ :=
  S.isLeftInvertible_iff_exists_pos_lower_bound

/-- **Proposition `\label{left-invrt2}`**: a `C₀`-semigroup `S` is left-invertible if and only if
there exist `α > 0` and `c > 0` such that `c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖`
for all `t ≥ 0` and `x : X`. -/
theorem leftInvertible_iff_exists_exp_lower_bound (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible ↔
      ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : X, c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖ :=
  S.isLeftInvertible_iff_exists_exp_lower_bound

end Characterizations

section RealLeftInvertibility

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Improper `L²` orbit bound from `Q ∈ lyapunovSolutionSet S` (line 231)**: for every
`Q ∈ lyapunovSolutionSet S` and every `x : X`,
`∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ Q x x`. -/
theorem setIntegral_Ioi_norm_sq_le_of_mem_lyapunovSolutionSet
    {S : StronglyContinuousSemigroup X} {Q : ConjugateDualOp ℝ X}
    (hQ : Q ∈ lyapunovSolutionSet S) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ Q x x := by
  obtain ⟨hpos, _⟩ := (mem_lyapunovSolutionSet_iff S Q).mp hQ
  have hstab : S.IsUniformlyExponentiallyStable :=
    isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet ⟨Q, hQ⟩
  have hdom_bound : ∀ y : S.domain,
      ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t (y : X)‖ ^ 2 ≤ Q (y : X) (y : X) := by
    intro y
    have hint : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t (y : X)‖ ^ 2) (Set.Ioi 0) :=
      (S.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq.mp hstab) (y : X)
    have htend : Tendsto
        (fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) ((n : ℝ) + 1), ‖S.realOperator t (y : X)‖ ^ 2)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t (y : X)‖ ^ 2)) := by
      have hunion : (⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
        refine ⟨fun ⟨_, ht0, _⟩ ↦ ht0, fun ht0 ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact ⟨n, ht0, by linarith⟩
      have hmono : Monotone (fun n : ℕ ↦ Set.Ioc (0 : ℝ) ((n : ℝ) + 1)) := by
        intro m n hmn
        refine Set.Ioc_subset_Ioc_right ?_
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      have h1 := MeasureTheory.tendsto_setIntegral_of_monotone
        (fun _ ↦ measurableSet_Ioc) hmono (hunion ▸ hint)
      rwa [hunion] at h1
    refine le_of_tendsto' htend fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsub := setIntegral_Ioc_norm_sq_le_sub_of_mem_lyapunovSolutionSet hQ y hn_pos
    have hnonneg :
        0 ≤ Q (S.realOperator ((n : ℝ) + 1) (y : X)) (S.realOperator ((n : ℝ) + 1) (y : X)) :=
      (isPositiveOp_real_iff Q).mp hpos _
    linarith
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp hstab
  have hcont_lhs : Continuous (fun z : X ↦ ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t z‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioi 0))
      (bound := fun t : ℝ ↦ (M * (‖x₀‖ + 1)) ^ 2 * Real.exp ((-2 * ε) * t)) ?_ ?_ ?_ ?_
    · refine .of_forall fun z ↦
        ((S.continuous_realOperator_apply z).norm.pow 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with z hz
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      have hM : 0 ≤ M := zero_le_one.trans hb.one_le
      have hz_le : ‖z‖ ≤ ‖x₀‖ + 1 := by
        have hdist : ‖z - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [norm_sub_norm_le z x₀]
      have hx_le : ‖S.realOperator t z‖ ≤ M * Real.exp (-ε * t) * (‖x₀‖ + 1) := by
        calc ‖S.realOperator t z‖
            ≤ ‖S.realOperator t‖ * ‖z‖ := (S.realOperator t).le_opNorm z
          _ ≤ (M * Real.exp (-ε * t)) * (‖x₀‖ + 1) :=
              mul_le_mul (hb.bound t ht0) hz_le (norm_nonneg z) (by positivity)
      have hexp : Real.exp (-ε * t) ^ 2 = Real.exp ((-2 * ε) * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc ‖S.realOperator t z‖ ^ 2
          ≤ (M * Real.exp (-ε * t) * (‖x₀‖ + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx_le 2
        _ = (M * (‖x₀‖ + 1)) ^ 2 * Real.exp ((-2 * ε) * t) := by
            rw [← hexp]; ring
    · exact (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul _
    · refine .of_forall fun t ↦
        ((S.realOperator t).continuous.continuousAt.norm.pow 2)
  have hcont_rhs : Continuous (fun z : X ↦ Q z z) :=
    (continuous_fst.clm_apply continuous_snd).comp (Q.continuous.prodMk continuous_id)
  have hclosed : IsClosed {z : X | ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t z‖ ^ 2 ≤ Q z z} :=
    isClosed_le hcont_lhs hcont_rhs
  have hsub : (S.domain : Set X) ⊆
      {z : X | ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t z‖ ^ 2 ≤ Q z z} :=
    fun y hy ↦ hdom_bound ⟨y, hy⟩
  exact hclosed.closure_subset_iff.mpr hsub (S.dense_domain x)

/-- **Theorem 8 (`1. ⇒ 2.`, real Banach space)**: if `S` is left-invertible, then every
`Q ∈ lyapunovSolutionSet S` is strongly positive. -/
theorem isStronglyPositiveOp_of_mem_lyapunovSolutionSet_of_isLeftInvertible
    {S : StronglyContinuousSemigroup X} (hli : S.IsLeftInvertible)
    {Q : ConjugateDualOp ℝ X} (hQ : Q ∈ lyapunovSolutionSet S) :
    IsStronglyPositiveOp Q := by
  obtain ⟨α, hα, c, hc, hlow⟩ := S.isLeftInvertible_iff_exists_exp_lower_bound.mp hli
  have hstab : S.IsUniformlyExponentiallyStable :=
    isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet ⟨Q, hQ⟩
  rw [isStronglyPositiveOp_real_iff]
  refine ⟨c ^ 2 / (2 * α), by positivity, fun x ↦ ?_⟩
  have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) :=
    (S.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq.mp hstab) x
  have hint_exp : IntegrableOn
      (fun t : ℝ ↦ (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2 * α) (by linarith) 0).const_mul _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) ≤ ‖S.realOperator t x‖ ^ 2 := by
    intro t ht
    have h1 := hlow t (Set.mem_Ioi.mp ht).le x
    have h2 : (c * Real.exp (-α * t) * ‖x‖) ^ 2 ≤ ‖S.realOperator t x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hexp : Real.exp (-α * t) ^ 2 = Real.exp ((-2 * α) * t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t)
        = (c * Real.exp (-α * t) * ‖x‖) ^ 2 := by
            rw [← hexp]
            ring
      _ ≤ ‖S.realOperator t x‖ ^ 2 := h2
  have hmono :
      ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) ≤
        ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 :=
    setIntegral_mono_on hint_exp hint_norm measurableSet_Ioi hpt
  have heval_exp :
      ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) =
        c ^ 2 / (2 * α) * ‖x‖ ^ 2 := by
    rw [integral_const_mul,
      integral_exp_mul_Ioi (a := -2 * α) (by linarith) 0,
      mul_zero, Real.exp_zero]
    field_simp [hα.ne']
  have hupper := setIntegral_Ioi_norm_sq_le_of_mem_lyapunovSolutionSet hQ x
  linarith

/-- **Theorem 8 (`2. ⇒ 1.`, real Banach space)**: on a real Banach space `X` topologically
isomorphic to a Hilbert space, if `S` is uniformly exponentially stable and every element in
`lyapunovSolutionSet S` is strongly positive, then `S` is left-invertible. -/
theorem isLeftInvertible_of_forall_lyapunovSolution_stronglyPositive
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℝ] H))
    {S : StronglyContinuousSemigroup X} (hstab : S.IsUniformlyExponentiallyStable)
    (hall : ∀ Q ∈ lyapunovSolutionSet S, IsStronglyPositiveOp Q) :
    S.IsLeftInvertible := by
  by_cases hnt : Nontrivial X
  · obtain ⟨P, hP⟩ := exists_stronglyPositiveOp_iff_isomorphic_hilbert.mpr hhilb
    obtain ⟨θ, hθ, hbound⟩ := (isStronglyPositiveOp_def P).mp hP
    let hS : ∀ (t : ℝ≥0) (c : ℝ) (x : X), S t (c • x) = c • S t x :=
      fun t c x ↦ map_smul (S t) c x
    let Q₀ := lyapunovGramianOp S hS hstab P θ
    have hQ₀_mem : Q₀ ∈ lyapunovSolutionSet S := by
      rw [mem_lyapunovSolutionSet_iff]
      refine ⟨isPositiveOp_lyapunovGramianOp S hS hstab hP.isPositiveOp hθ,
        (satisfiesLyapunovIneq_iff S Q₀).mpr fun x ↦ ?_⟩
      have hadd := lyapunovGramianOp_generator_add S hS hstab P θ x
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hadd
      rw [hadd]
      have h1 : ‖(x : X)‖ ^ 2 ≤ θ⁻¹ * P (x : X) (x : X) := by
        rw [inv_mul_eq_div, le_div_iff₀' hθ]
        exact (hbound (x : X)).1
      linarith
    have hQ₀_sp : IsStronglyPositiveOp Q₀ := hall Q₀ hQ₀_mem
    obtain ⟨η, hη, hη_bound⟩ := (isStronglyPositiveOp_def Q₀).mp hQ₀_sp
    have hP_pos : 0 < ‖P‖ := by
      by_contra! hle
      have hP0 : P = 0 := norm_le_zero_iff.mp hle
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      have h1 := (hbound x).1
      rw [hP0] at h1
      simp only [zero_apply, map_zero] at h1
      have : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos_term : 0 < θ * ‖x‖ ^ 2 := by positivity
      linarith
    let ε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose
    let hε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.1
    let M := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose
    let hb := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose_spec
    refine S.isLeftInvertible_of_setIntegral_Ioi_norm_sq_ge hstab
      (δ := η * θ / ‖P‖) (by positivity) fun x ↦ ?_
    have hint_P : IntegrableOn
        (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t x)) (Set.Ioi 0) := by
      have hcont : Continuous (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t x)) := by
        have heval : Continuous (fun p : ConjugateDual ℝ X × X ↦ p.1 p.2) :=
          IsBoundedBilinearMap.continuous (𝕜 := ℝ)
            { add_left := fun _ _ _ ↦ add_apply _ _ _
              smul_left := fun _ _ _ ↦ smul_apply _ _ _
              add_right := fun _ _ _ ↦ map_add _ _ _
              smul_right := fun c (f : ConjugateDual ℝ X) (y : X) ↦ map_smul f c y
              bound := ⟨1, zero_lt_one, fun (f : ConjugateDual ℝ X) (y : X) ↦ by
                simpa only [one_mul] using f.le_opNorm y⟩ }
        exact heval.comp ((P.continuous.comp (S.continuous_realOperator_apply x)).prodMk
          (S.continuous_realOperator_apply x))
      have hdom : IntegrableOn
          (fun t : ℝ ↦ (‖P‖ * M ^ 2 * ‖x‖ * ‖x‖) * Real.exp ((-2 * ε) * t)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      have hM : 0 ≤ M := zero_le_one.trans hb.one_le
      have hx : ‖S.realOperator t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ :=
        ((S.realOperator t).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg x))
      have hexp : Real.exp (-ε * t) * Real.exp (-ε * t) = Real.exp ((-2 * ε) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖P (S.realOperator t x) (S.realOperator t x)‖
          ≤ ‖P‖ * ‖S.realOperator t x‖ * ‖S.realOperator t x‖ :=
            norm_conjugateDualOp_apply_le P _ _
        _ ≤ ‖P‖ * (M * Real.exp (-ε * t) * ‖x‖) * (M * Real.exp (-ε * t) * ‖x‖) := by gcongr
        _ = (‖P‖ * M ^ 2 * ‖x‖ * ‖x‖) * Real.exp ((-2 * ε) * t) := by rw [← hexp]; ring
    have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) :=
      (S.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq.mp hstab) x
    have hQ₀_le : Q₀ x x ≤ (θ⁻¹ * ‖P‖) * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
      dsimp only [Q₀]
      rw [lyapunovGramianOp_apply, RCLike.ofReal_real_eq_id, id_eq, ← integral_const_mul]
      rw [mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (hint_P.const_mul _) ((hint_norm.const_mul ‖P‖).const_mul θ⁻¹)
        measurableSet_Ioi fun t _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hθ.le)
      calc P (S.realOperator t x) (S.realOperator t x)
          ≤ ‖P (S.realOperator t x) (S.realOperator t x)‖ := le_abs_self _
        _ ≤ ‖P‖ * ‖S.realOperator t x‖ * ‖S.realOperator t x‖ :=
            norm_conjugateDualOp_apply_le P _ _
        _ = ‖P‖ * ‖S.realOperator t x‖ ^ 2 := by ring
    have hlow_Q₀ : η * ‖x‖ ^ 2 ≤ Q₀ x x := (hη_bound x).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hP_pos]
    have hmul : (η * ‖x‖ ^ 2) * θ ≤ ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
      have h1 : θ * Q₀ x x ≤ ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hQ₀_le hθ.le
        have hcancel : θ * (θ⁻¹ * ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2) =
            ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
          field_simp [hθ.ne']
        linarith
      nlinarith
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact S.isLeftInvertible_subsingleton

/-- **Theorem 8 (equivalence on Hilbert-isomorphic real Banach spaces)**: if `X` is topologically
isomorphic to a real Hilbert space and `S` is uniformly exponentially stable, then `S` is
left-invertible if and only if every element in `lyapunovSolutionSet S` is strongly positive. -/
theorem isLeftInvertible_iff_forall_lyapunovSolution_stronglyPositive
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℝ] H))
    {S : StronglyContinuousSemigroup X} (hstab : S.IsUniformlyExponentiallyStable) :
    S.IsLeftInvertible ↔ ∀ Q ∈ lyapunovSolutionSet S, IsStronglyPositiveOp Q :=
  ⟨fun hli _ hQ ↦ isStronglyPositiveOp_of_mem_lyapunovSolutionSet_of_isLeftInvertible hli hQ,
    isLeftInvertible_of_forall_lyapunovSolution_stronglyPositive hhilb hstab⟩

end RealLeftInvertibility

section ComplexLeftInvertibility

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Improper `L²` orbit bound from `Q ∈ complexLyapunovSolutionSet S hS` (line 231)**: for every
`Q ∈ complexLyapunovSolutionSet S hS` and every `x : X`,
`∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ RCLike.re (Q x x)`. -/
theorem setIntegral_Ioi_norm_sq_le_of_mem_complexLyapunovSolutionSet
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ RCLike.re (Q x x) := by
  let Q_real : ConjugateDualOp ℝ X :=
    LinearMap.mkContinuous
      { toFun := fun z ↦
          LinearMap.mkContinuous
            { toFun := fun y ↦ RCLike.re (Q z y)
              map_add' := fun y₁ y₂ ↦ by simp [map_add]
              map_smul' := fun r y ↦ by
                have hsmul : (Q z) (r • y) = ((r : ℂ)) * (Q z y) := by
                  have h1 : (Q z) ((r : ℂ) • y) = starRingEnd ℂ (r : ℂ) • (Q z y) :=
                    map_smulₛₗ (Q z) (r : ℂ) y
                  simpa [RCLike.conj_ofReal, smul_eq_mul] using h1
                change ((Q z) (r • y)).re = r * (Q z y).re
                rw [hsmul, Complex.re_ofReal_mul] }
            (‖Q‖ * ‖z‖)
            (fun y ↦ by
              change |RCLike.re (Q z y)| ≤ ‖Q‖ * ‖z‖ * ‖y‖
              exact (RCLike.abs_re_le_norm (Q z y)).trans (norm_conjugateDualOp_apply_le Q z y))
        map_add' := fun z₁ z₂ ↦ by
          ext y
          change RCLike.re (Q (z₁ + z₂) y) = RCLike.re (Q z₁ y) + RCLike.re (Q z₂ y)
          simp [map_add]
        map_smul' := fun r z ↦ by
          ext y
          have hsmul : Q ((r : ℂ) • z) y = ((r : ℂ)) * Q z y := by
            rw [map_smul]
            rfl
          change (Q ((r : ℂ) • z) y).re = r * (Q z y).re
          rw [hsmul, Complex.re_ofReal_mul] }
      ‖Q‖
      (fun z ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        change |RCLike.re (Q z y)| ≤ ‖Q‖ * ‖z‖ * ‖y‖
        exact (RCLike.abs_re_le_norm (Q z y)).trans (norm_conjugateDualOp_apply_le Q z y))
  obtain ⟨hpos, hlyap⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  have hmem_real : Q_real ∈ lyapunovSolutionSet S := by
    rw [mem_lyapunovSolutionSet_iff]
    refine ⟨?_, ?_⟩
    · rw [isPositiveOp_real_iff]
      intro z
      exact hpos.re_nonneg z
    · refine (satisfiesLyapunovIneq_iff S Q_real).mpr fun z ↦ ?_
      have hzC : (z : X) ∈ S.complexDomain hS := (S.mem_complexDomain_iff hS z).mpr z.property
      have hgen : S.generator ⟨z, by rw [S.generator_domain]; exact z.property⟩ =
          S.complexGenerator hS ⟨z, by rw [S.complexGenerator_domain hS]; exact hzC⟩ :=
        (S.complexGenerator_apply hS ⟨z, by rw [S.complexGenerator_domain hS]; exact hzC⟩).symm
      have hstep := (satisfiesComplexLyapunovIneq_iff S hS Q).mp hlyap ⟨z, hzC⟩
      change RCLike.re (Q (S.generator ⟨z, by rw [S.generator_domain]; exact z.property⟩) z) +
        RCLike.re (Q z (S.generator ⟨z, by rw [S.generator_domain]; exact z.property⟩)) ≤
        -‖(z : X)‖ ^ 2
      rw [hgen, ← map_add]
      exact hstep
  exact setIntegral_Ioi_norm_sq_le_of_mem_lyapunovSolutionSet hmem_real x

/-- **Theorem 8 (`1. ⇒ 2.`, complex Banach space)**: if `S` is complex-linear and
left-invertible, then every `Q ∈ complexLyapunovSolutionSet S hS` is strongly positive. -/
theorem isStronglyPositiveOp_of_mem_complexLyapunovSolutionSet_of_isLeftInvertible
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) (hli : S.IsLeftInvertible)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS) :
    IsStronglyPositiveOp Q := by
  obtain ⟨α, hα, c, hc, hlow⟩ := S.isLeftInvertible_iff_exists_exp_lower_bound.mp hli
  have hstab : S.IsUniformlyExponentiallyStable :=
    isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet hS ⟨Q, hQ⟩
  obtain ⟨hpos, _⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  rw [isStronglyPositiveOp_iff]
  refine ⟨c ^ 2 / (2 * α), by positivity, fun x ↦ ⟨?_, hpos.im_eq_zero x⟩⟩
  have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) :=
    (S.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq.mp hstab) x
  have hint_exp : IntegrableOn
      (fun t : ℝ ↦ (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2 * α) (by linarith) 0).const_mul _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) ≤ ‖S.realOperator t x‖ ^ 2 := by
    intro t ht
    have h1 := hlow t (Set.mem_Ioi.mp ht).le x
    have h2 : (c * Real.exp (-α * t) * ‖x‖) ^ 2 ≤ ‖S.realOperator t x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hexp : Real.exp (-α * t) ^ 2 = Real.exp ((-2 * α) * t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t)
        = (c * Real.exp (-α * t) * ‖x‖) ^ 2 := by
            rw [← hexp]
            ring
      _ ≤ ‖S.realOperator t x‖ ^ 2 := h2
  have hmono :
      ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) ≤
        ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 :=
    setIntegral_mono_on hint_exp hint_norm measurableSet_Ioi hpt
  have heval_exp :
      ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) =
        c ^ 2 / (2 * α) * ‖x‖ ^ 2 := by
    rw [integral_const_mul,
      integral_exp_mul_Ioi (a := -2 * α) (by linarith) 0,
      mul_zero, Real.exp_zero]
    field_simp [hα.ne']
  have hupper := setIntegral_Ioi_norm_sq_le_of_mem_complexLyapunovSolutionSet hS hQ x
  linarith

/-- **Theorem 8 (`2. ⇒ 1.`, complex Banach space)**: on a complex Banach space `X` topologically
isomorphic to a Hilbert space, if `S` is complex-linear and uniformly exponentially stable and every
element in `complexLyapunovSolutionSet S hS` is strongly positive, then `S` is left-invertible. -/
theorem isLeftInvertible_of_forall_complexLyapunovSolution_stronglyPositive
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℂ] H))
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hstab : S.IsUniformlyExponentiallyStable)
    (hall : ∀ Q ∈ complexLyapunovSolutionSet S hS, IsStronglyPositiveOp Q) :
    S.IsLeftInvertible := by
  by_cases hnt : Nontrivial X
  · obtain ⟨P, hP⟩ := exists_stronglyPositiveOp_iff_isomorphic_hilbert.mpr hhilb
    obtain ⟨θ, hθ, hbound⟩ := (isStronglyPositiveOp_def P).mp hP
    let hSC : ∀ (t : ℝ≥0) (c : ℂ) (x : X), S t (c • x) = c • S t x := S.isComplexLinear_iff.mp hS
    let Q₀ := lyapunovGramianOp S hSC hstab P θ
    have hQ₀_mem : Q₀ ∈ complexLyapunovSolutionSet S hS := by
      rw [mem_complexLyapunovSolutionSet_iff]
      refine ⟨isPositiveOp_lyapunovGramianOp S hSC hstab hP.isPositiveOp hθ,
        (satisfiesComplexLyapunovIneq_iff S hS Q₀).mpr fun x ↦ ?_⟩
      have hxR : (x : X) ∈ S.domain := (S.mem_complexDomain_iff hS x).mp x.property
      have hgen : S.complexGenerator hS ⟨x,
        by rw [S.complexGenerator_domain hS]; exact x.property⟩ =
          S.generator ⟨x, by rw [S.generator_domain]; exact hxR⟩ :=
        S.complexGenerator_apply hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩
      rw [hgen]
      have hadd := lyapunovGramianOp_generator_add S hSC hstab P θ ⟨x, hxR⟩
      rw [hadd]
      have hcoe : ((RCLike.re (P (x : X) (x : X)) : ℝ) : ℂ) = P (x : X) (x : X) :=
        hP.isPositiveOp.coe_re_eq (x : X)
      rw [← hcoe]
      change (-((θ⁻¹ : ℝ) : ℂ) * ((RCLike.re (P (x : X) (x : X)) : ℝ) : ℂ)).re ≤ -‖(x : X)‖ ^ 2
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1 : ‖(x : X)‖ ^ 2 ≤ θ⁻¹ * RCLike.re (P (x : X) (x : X)) := by
        rw [inv_mul_eq_div, le_div_iff₀' hθ]
        exact (hbound (x : X)).1
      linarith
    have hQ₀_sp : IsStronglyPositiveOp Q₀ := hall Q₀ hQ₀_mem
    obtain ⟨η, hη, hη_bound⟩ := (isStronglyPositiveOp_def Q₀).mp hQ₀_sp
    have hP_pos : 0 < ‖P‖ := hP.opNorm_pos
    let ε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose
    let hε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.1
    let M := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose
    let hb := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose_spec
    refine S.isLeftInvertible_of_setIntegral_Ioi_norm_sq_ge hstab
      (δ := η * θ / ‖P‖) (by positivity) fun x ↦ ?_
    have hint_P : IntegrableOn
        (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t x)) (Set.Ioi 0) := by
      have hcont : Continuous (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t x)) := by
        have heval : Continuous (fun p : ConjugateDual ℂ X × X ↦ p.1 p.2) :=
          IsBoundedBilinearMap.continuous (𝕜 := ℝ)
            { add_left := fun _ _ _ ↦ add_apply _ _ _
              smul_left := fun _ _ _ ↦ smul_apply _ _ _
              add_right := fun _ _ _ ↦ map_add _ _ _
              smul_right := fun c (f : ConjugateDual ℂ X) (y : X) ↦ by
                dsimp
                rw [← algebraMap_smul ℂ c y, map_smulₛₗ, RCLike.algebraMap_eq_ofReal,
                  RCLike.conj_ofReal, smul_eq_mul]
                rfl
              bound := ⟨1, zero_lt_one, fun (f : ConjugateDual ℂ X) (y : X) ↦ by
                simpa only [one_mul] using f.le_opNorm y⟩ }
        exact heval.comp ((P.continuous.comp (S.continuous_realOperator_apply x)).prodMk
          (S.continuous_realOperator_apply x))
      have hdom : IntegrableOn
          (fun t : ℝ ↦ (‖P‖ * M ^ 2 * ‖x‖ * ‖x‖) * Real.exp ((-2 * ε) * t)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul _
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      have hM : 0 ≤ M := zero_le_one.trans hb.one_le
      have hx : ‖S.realOperator t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ :=
        ((S.realOperator t).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg x))
      have hexp : Real.exp (-ε * t) * Real.exp (-ε * t) = Real.exp ((-2 * ε) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖P (S.realOperator t x) (S.realOperator t x)‖
          ≤ ‖P‖ * ‖S.realOperator t x‖ * ‖S.realOperator t x‖ :=
            norm_conjugateDualOp_apply_le P _ _
        _ ≤ ‖P‖ * (M * Real.exp (-ε * t) * ‖x‖) * (M * Real.exp (-ε * t) * ‖x‖) := by gcongr
        _ = (‖P‖ * M ^ 2 * ‖x‖ * ‖x‖) * Real.exp ((-2 * ε) * t) := by rw [← hexp]; ring
    have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) :=
      (S.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq.mp hstab) x
    have hint_re :
        IntegrableOn (fun t : ℝ ↦ RCLike.re (P (S.realOperator t x) (S.realOperator t x)))
          (Set.Ioi 0) :=
      (RCLike.reCLM (K := ℂ)).integrable_comp hint_P
    have hre_eq :
        RCLike.re (∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t x)) =
          ∫ t in Set.Ioi (0 : ℝ), RCLike.re (P (S.realOperator t x) (S.realOperator t x)) :=
      (RCLike.reCLM.integral_comp_comm hint_P).symm
    have hQ₀_le : RCLike.re (Q₀ x x) ≤
        (θ⁻¹ * ‖P‖) * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
      dsimp only [Q₀]
      rw [lyapunovGramianOp_apply, RCLike.re_ofReal_mul, hre_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hθ.le)
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_re (hint_norm.const_mul ‖P‖) measurableSet_Ioi fun t _ ↦ ?_
      calc RCLike.re (P (S.realOperator t x) (S.realOperator t x))
          ≤ ‖P (S.realOperator t x) (S.realOperator t x)‖ := RCLike.re_le_norm _
        _ ≤ ‖P‖ * ‖S.realOperator t x‖ * ‖S.realOperator t x‖ :=
            norm_conjugateDualOp_apply_le P _ _
        _ = ‖P‖ * ‖S.realOperator t x‖ ^ 2 := by ring
    have hlow_Q₀ : η * ‖x‖ ^ 2 ≤ RCLike.re (Q₀ x x) := (hη_bound x).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hP_pos]
    have hmul : (η * ‖x‖ ^ 2) * θ ≤ ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
      have h1 : θ * RCLike.re (Q₀ x x) ≤
          ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hQ₀_le hθ.le
        have hcancel : θ * (θ⁻¹ * ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2) =
            ‖P‖ * ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
          field_simp [hθ.ne']
        linarith
      nlinarith
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact S.isLeftInvertible_subsingleton

/-- **Theorem 8 (equivalence on Hilbert-isomorphic complex Banach spaces)**: if `X` is topologically
isomorphic to a complex Hilbert space and `S` is complex-linear and uniformly exponentially stable,
then `S` is left-invertible if and only if every element in `complexLyapunovSolutionSet S hS` is
strongly positive. -/
theorem isLeftInvertible_iff_forall_complexLyapunovSolution_stronglyPositive
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℂ] H))
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hstab : S.IsUniformlyExponentiallyStable) :
    S.IsLeftInvertible ↔ ∀ Q ∈ complexLyapunovSolutionSet S hS, IsStronglyPositiveOp Q :=
  ⟨fun hli _ hQ ↦
      isStronglyPositiveOp_of_mem_complexLyapunovSolutionSet_of_isLeftInvertible hS hli hQ,
    isLeftInvertible_of_forall_complexLyapunovSolution_stronglyPositive hhilb hS hstab⟩

end ComplexLeftInvertibility

section HilbertSeparationWitnesses

/-- **Positive infinite-dimensional witness for Theorem 8**: on real `ℓ²(ℕ)`, the multiplication
semigroup `S` with constant rate `1` (`S(t) x = e^{-t} x`) has nonempty `lyapunovSolutionSet S`
and every `Q ∈ lyapunovSolutionSet S` is strongly positive. -/
theorem lpMultiplication_const_one_forall_lyapunovSolution_stronglyPositive :
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
      (fun _ ↦ 1) 1 (fun _ ↦ le_rfl)
    (lyapunovSolutionSet S).Nonempty ∧
      ∀ Q ∈ lyapunovSolutionSet S, IsStronglyPositiveOp Q := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
    (fun _ ↦ 1) 1 (fun _ ↦ le_rfl)
  obtain ⟨hstab, hli⟩ := TauCeti.Semigroups.lpMultiplication_const_one_isStable_and_isLeftInvertible
  have hhilb : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] H) :=
    ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
      ⟨ContinuousLinearEquiv.refl ℝ _⟩⟩
  refine ⟨(isUniformlyExponentiallyStable_iff_nonempty_lyapunovSolutionSet hhilb S).mp hstab, ?_⟩
  exact (isLeftInvertible_iff_forall_lyapunovSolution_stronglyPositive hhilb hstab).mp hli

/-- **Negative separation witness for Theorem 8**: on real `ℓ²(ℕ)`, the multiplication semigroup
`S` with unbounded rate `n + 1` (`(S(t) x)_n = e^{-(n + 1) t} x_n`) has nonempty
`lyapunovSolutionSet S` (being uniformly exponentially stable) yet admits a Lyapunov solution
`Q ∈ lyapunovSolutionSet S` that is **not** strongly positive. -/
theorem lpMultiplication_nat_add_one_exists_lyapunovSolution_not_stronglyPositive :
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
      (fun n : ℕ ↦ (n : ℝ) + 1) 1 (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (lyapunovSolutionSet S).Nonempty ∧
      ∃ Q ∈ lyapunovSolutionSet S, ¬ IsStronglyPositiveOp Q := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
    (fun n : ℕ ↦ (n : ℝ) + 1) 1 (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨hstab, _, hnli⟩ :=
    TauCeti.Semigroups.lpMultiplication_nat_add_one_stable_injective_not_isLeftInvertible
  have hhilb : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] H) :=
    ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance,
      ⟨ContinuousLinearEquiv.refl ℝ _⟩⟩
  refine ⟨(isUniformlyExponentiallyStable_iff_nonempty_lyapunovSolutionSet hhilb S).mp hstab, ?_⟩
  by_contra! hall
  exact hnli ((isLeftInvertible_iff_forall_lyapunovSolution_stronglyPositive hhilb hstab).mpr hall)

end HilbertSeparationWitnesses

end Papers.arxiv_2104_01424

end
