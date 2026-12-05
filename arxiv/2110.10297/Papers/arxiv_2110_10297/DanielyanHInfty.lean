module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Danielyan, Spyros Pasias, "On a
   boundary property of Blaschke products", arXiv:2110.10297, https://arxiv.org/abs/2110.10297.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Papers.arxiv_2110_10297.Defs
public import Papers.arxiv_2110_10297.FatouPotential

import PaperLib.Analysis.Complex.InnerFunction.Radial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Theorem C (Danielyan 2020) and Lohwater–Piranian Corollary

This module formalizes Theorem C of Arthur A. Danielyan and Spyros Pasias, *On a boundary
property of Blaschke products* (`arXiv:2110.10297`, originally proved by Danielyan in *Anal.
Math. Phys.* **10** (2020), Art. 28) and its Lohwater–Piranian corollary, using the boundary-limit
API from `Papers.arxiv_2110_10297.Defs` and the closed-null radially oscillating building blocks
from `Papers.arxiv_2110_10297.FatouPotential` under standard Lean axioms:

* `Papers.arxiv_2110_10297.danielyan_hInfty_necessity`: necessity direction of Theorem C
  showing that if $f \in H^\infty(\Delta)$ has no radial limits on $E \subseteq T$ and unrestricted
  limits on $T \setminus E$, then $E$ is an $F_\sigma$ set of Lebesgue measure zero.
* `Papers.arxiv_2110_10297.danielyan_hInfty_sufficiency`: sufficiency direction of Theorem C
  constructing a contraction $f \in H^\infty(\Delta)$ with `HasBoundaryBehaviorOn f E`.
* `Papers.arxiv_2110_10297.theorem_C`: full equivalence of Theorem C.
* `Papers.arxiv_2110_10297.lohwater_piranian_corollary`: Lohwater–Piranian radial-limit
  corollary of Theorem C.

## Source correspondence

Corresponds to `main.tex`:
- Section 1, lines 85–88 & 111–112: `danielyan_hInfty_necessity`,
  `danielyan_hInfty_sufficiency`, `theorem_C`.
- Section 1, lines 117–121: `lohwater_piranian_corollary`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_10297

open Complex MeasureTheory Metric Filter PaperLib Set Topology
open scoped ENNReal NNReal

private lemma ofReal_mul_coe_circle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ζ : Circle) :
    (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe,
    mul_one]
  exact hr1

private lemma radial_tendsto_nhdsWithin_ball (ζ : Circle) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * (ζ : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) * (ζ : ℂ)) :=
      continuous_ofReal.mul continuous_const
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 ζ

private def hInftyEvalCLM (z : ball (0 : ℂ) 1) :
    HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ F.1 z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun F ↦ by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm F.1 z

private lemma coe_tsum_hInfty_apply {S : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hS : Summable S) (z : ball (0 : ℂ) 1) :
    (∑' n : ℕ, S n).1 z = ∑' n : ℕ, (S n).1 z :=
  (hInftyEvalCLM z).map_tsum hS

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Necessity half of Theorem C: if `f ∈ H^\infty(\Delta)` has `HasBoundaryBehaviorOn f E`, then
`E` is an $F_\sigma$ set on `T = Circle` of Lebesgue measure zero. -/
theorem danielyan_hInfty_necessity {E : Set Circle}
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hbeh : HasBoundaryBehaviorOn f E) :
    Descriptive.IsBoldfaceSigma0 2 E ∧ circleLebesgueMeasure E = 0 := by
  have hno_rad := (hasBoundaryBehaviorOn_iff.mp hbeh).1
  have hunr := (hasBoundaryBehaviorOn_iff.mp hbeh).2
  have hfsigma_C : Descriptive.IsBoldfaceSigma0 2 (((↑) : Circle → ℂ) '' E) := by
    refine Complex.isBoldfaceSigma0_two_of_no_radial_and_compl_unrestricted (f := bcfZeroExtend f.1)
      (fun _ ⟨ζ, _, hEq⟩ ↦ hEq ▸ ζ.2) ?_ ?_
    · rintro _ ⟨ζ, hζE, rfl⟩ ⟨L, hL⟩
      exact hno_rad ζ hζE
        (hasSomeCircleRadialLimitAt_iff.mpr ⟨L, hasCircleRadialLimitAt_iff.mpr hL⟩)
    · rintro z ⟨hzS, hzNot⟩
      let ζ : Circle := ⟨z, hzS⟩
      have hζNot : ζ ∈ Eᶜ := fun hζE ↦ hzNot ⟨ζ, hζE, rfl⟩
      obtain ⟨L, hL⟩ := hasSomeCircleUnrestrictedLimitAt_iff.mp (hunr ζ hζNot)
      exact ⟨L, hasCircleUnrestrictedLimitAt_iff.mp hL⟩
  have hfsigma : Descriptive.IsBoldfaceSigma0 2 E := by
    have hpre : (((↑) : Circle → ℂ) ⁻¹' (((↑) : Circle → ℂ) '' E)) = E :=
      Set.preimage_image_eq E Subtype.val_injective
    rw [← hpre]
    exact hfsigma_C.preimage continuous_subtype_val
  have hnull : circleLebesgueMeasure E = 0 := by
    rw [← unitCircleMeasure_image_coe]
    have hae := ae_exists_radial_limit_of_isBoundedHolomorphicOn
      (isBoundedHolomorphicOn_bcfZeroExtend f)
    rw [ae_iff] at hae
    refine measure_mono_null (fun ξ hξ ↦ ?_) hae
    rcases hξ with ⟨ζ, hζE, rfl⟩
    intro hlim
    exact hno_rad ζ hζE (hasSomeCircleRadialLimitAt_iff.mpr
      ⟨innerRadialMap (bcfZeroExtend f.1) (ζ : ℂ),
        hasCircleRadialLimitAt_tendsto_iff.mpr hlim⟩)
  exact ⟨hfsigma, hnull⟩

/-- Sufficiency half of Theorem C: for every $F_\sigma$ subset `E` of `Circle` of Lebesgue measure
zero, there exists `f ∈ H^\infty(\Delta)` with `‖f‖ ≤ 1` satisfying `HasBoundaryBehaviorOn f E`. -/
theorem danielyan_hInfty_sufficiency {E : Set Circle}
    (hE_fsigma : Descriptive.IsBoldfaceSigma0 2 E)
    (hE_null : circleLebesgueMeasure E = 0) :
    ∃ f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ‖f‖ ≤ 1 ∧ HasBoundaryBehaviorOn f E := by
  obtain ⟨F, hF_closed, rfl⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hE_fsigma
  have hF_null : ∀ n : ℕ, circleLebesgueMeasure (F n) = 0 := fun n ↦
    measure_mono_null (Set.subset_iUnion F n) hE_null
  choose g hg_norm hg_unr hg_osc using fun n ↦
    exists_oscillating_hInfty_of_isClosed_null (hF_closed n) (hF_null n)
  let c₀ : ℝ := 2 * Real.exp (-2 * Real.pi)
  have hc₀_pos : 0 < c₀ := by positivity
  let q : ℝ := min (1 / 4) (c₀ / 8)
  have hq_pos : 0 < q := lt_min (by norm_num) (by positivity)
  have hq_le_quarter : q ≤ 1 / 4 := min_le_left _ _
  have hq_le_c0 : q ≤ c₀ / 8 := min_le_right _ _
  have hq_lt_one : q < 1 := by linarith
  let w : ℕ → ℝ := fun n ↦ (1 - q) * q ^ n
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by
    dsimp only [w]
    exact mul_nonneg (by linarith) (pow_nonneg hq_pos.le n)
  have hw_sum : HasSum w 1 := by
    have hgeom : HasSum (fun n : ℕ ↦ q ^ n) (1 - q)⁻¹ :=
      hasSum_geometric_of_lt_one hq_pos.le hq_lt_one
    have h1q : 1 - q ≠ 0 := by linarith
    simpa [w, mul_inv_cancel₀ h1q] using hgeom.mul_left (1 - q)
  have hterm_norm : ∀ n : ℕ, ‖(w n : ℂ) • g n‖ ≤ w n := fun n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg n)]
    exact mul_le_of_le_one_right (hw_nonneg n) (hg_norm n)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(w n : ℂ) • g n‖) :=
    hw_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
  have hS_sum : Summable (fun n : ℕ ↦ (w n : ℂ) • g n) := hnorm_sum.of_norm
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := ∑' n : ℕ, (w n : ℂ) • g n
  have hf_norm : ‖f‖ ≤ 1 :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((Summable.tsum_le_tsum hterm_norm hnorm_sum hw_sum.summable).trans_eq hw_sum.tsum_eq)
  refine ⟨f, hf_norm, hasBoundaryBehaviorOn_iff.mpr ⟨?_, ?_⟩⟩
  · intro ζ hζE hL_ex
    obtain ⟨L_f, hLf⟩ := hasSomeCircleRadialLimitAt_iff.mp hL_ex
    classical
    have hex : ∃ n : ℕ, ζ ∈ F n := mem_iUnion.mp hζE
    let n₀ : ℕ := Nat.find hex
    have hn₀_mem : ζ ∈ F n₀ := Nat.find_spec hex
    have hn₀_min : ∀ k < n₀, ζ ∈ (F k)ᶜ := fun k hk ↦ Nat.find_min hex hk
    let H : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      ∑ k ∈ Finset.range n₀, (w k : ℂ) • g k
    let R : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      ∑' k : ℕ, (w (k + (n₀ + 1)) : ℂ) • g (k + (n₀ + 1))
    have hf_split : f = H + (w n₀ : ℂ) • g n₀ + R := by
      have hsplit := (hS_sum.sum_add_tsum_nat_add (n₀ + 1)).symm
      rw [Finset.sum_range_succ] at hsplit
      exact hsplit
    have hH_rad : ∃ L_H : ℂ, HasCircleRadialLimitAt H ζ L_H := by
      have hterm_rad : ∀ k : ℕ, ∃ M : ℂ, k < n₀ →
          Tendsto (fun r : ℝ ↦ (w k : ℂ) * bcfZeroExtend (g k).1 ((r : ℂ) * (ζ : ℂ)))
            (𝓝[<] (1 : ℝ)) (𝓝 M) := by
        intro k
        by_cases hk : k < n₀
        · obtain ⟨M, hM⟩ := hasSomeCircleUnrestrictedLimitAt_iff.mp (hg_unr k ζ (hn₀_min k hk))
          have hM' : Tendsto (bcfZeroExtend (g k).1) (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 M) :=
            hasCircleUnrestrictedLimitAt_tendsto_iff.mp hM
          exact ⟨(w k : ℂ) * M, fun _ ↦
            (hM'.comp (radial_tendsto_nhdsWithin_ball ζ)).const_mul _⟩
        · exact ⟨0, fun h ↦ False.elim (hk h)⟩
      choose M hM using hterm_rad
      refine ⟨∑ k ∈ Finset.range n₀, M k, hasCircleRadialLimitAt_tendsto_iff.mpr ?_⟩
      refine (tendsto_sum_finset (Finset.range n₀)
        fun k hk ↦ hM k (Finset.mem_range.mp hk)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hz : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 :=
        ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 ζ
      rw [bcfZeroExtend_of_mem _ hz]
      have hsum_val : H.1 ⟨(r : ℂ) * (ζ : ℂ), hz⟩ =
          ∑ k ∈ Finset.range n₀, ((w k : ℂ) • g k).1 ⟨(r : ℂ) * (ζ : ℂ), hz⟩ :=
        map_sum (hInftyEvalCLM ⟨(r : ℂ) * (ζ : ℂ), hz⟩)
          (fun k ↦ (w k : ℂ) • g k) (Finset.range n₀)
      rw [hsum_val]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← bcfZeroExtend_of_mem _ hz, bcfZeroExtend_smul_of_mem _ _ hz]
    obtain ⟨L_H, hLH⟩ := hH_rad
    have hR_norm : ‖R‖ ≤ q * q ^ n₀ := by
      have hw_tail : HasSum (fun k : ℕ ↦ w (k + (n₀ + 1))) (q * q ^ n₀) := by
        have hEq : (fun k : ℕ ↦ w (k + (n₀ + 1))) = fun k : ℕ ↦ (q * q ^ n₀) * w k := by
          ext k; dsimp only [w]; ring
        rw [hEq]
        simpa using hw_sum.mul_left (q * q ^ n₀)
      have hR_norm_sum : Summable (fun k : ℕ ↦ ‖(w (k + (n₀ + 1)) : ℂ) • g (k + (n₀ + 1))‖) :=
        hw_tail.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ hterm_norm (k + (n₀ + 1)))
      exact (norm_tsum_le_tsum_norm hR_norm_sum).trans
        ((Summable.tsum_le_tsum (fun k ↦ hterm_norm (k + (n₀ + 1)))
          hR_norm_sum hw_tail.summable).trans_eq hw_tail.tsum_eq)
    let T : HInftyBanachAlg (ball (0 : ℂ) 1) := (w n₀ : ℂ) • g n₀ + R
    have hf_eq_HT : f = H + T := by dsimp only [T]; rw [← add_assoc, ← hf_split]
    have hT_rad : Tendsto (fun r : ℝ ↦ bcfZeroExtend T.1 ((r : ℂ) * (ζ : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 (L_f - L_H)) := by
      have hsub := hasCircleRadialLimitAt_tendsto_iff.mp (hLf.sub hLH)
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hz : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 :=
        ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 ζ
      rw [hf_eq_HT, add_sub_cancel_left]
    let ε : ℝ := (c₀ / 8) * q ^ n₀
    have hε_pos : 0 < ε := mul_pos (by positivity) (pow_pos hq_pos n₀)
    have hev_T : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        ‖bcfZeroExtend T.1 ((r : ℂ) * (ζ : ℂ)) - (L_f - L_H)‖ < ε :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hT_rad).eventually (gt_mem_nhds hε_pos)
    obtain ⟨r₀, hr₀_lt, hr₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_T
    obtain ⟨r₁, hr₁, r₂, hr₂, hosc⟩ := hg_osc n₀ ζ hn₀_mem r₀ hr₀_lt
    have hr₁_r₀ : r₁ ∈ Ioo r₀ 1 := ⟨lt_of_le_of_lt (le_max_right 0 r₀) hr₁.1, hr₁.2⟩
    have hr₂_r₀ : r₂ ∈ Ioo r₀ 1 := ⟨lt_of_le_of_lt (le_max_right 0 r₀) hr₂.1, hr₂.2⟩
    have hr₁_01 : r₁ ∈ Ioo 0 1 := ⟨lt_of_le_of_lt (le_max_left 0 r₀) hr₁.1, hr₁.2⟩
    have hr₂_01 : r₂ ∈ Ioo 0 1 := ⟨lt_of_le_of_lt (le_max_left 0 r₀) hr₂.1, hr₂.2⟩
    have hT_diff_lt :
        ‖bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ))‖ < 2 * ε := by
      have h1 : ‖bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) - (L_f - L_H)‖ < ε := hr₀_sub hr₁_r₀
      have h2 : ‖bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ)) - (L_f - L_H)‖ < ε := hr₀_sub hr₂_r₀
      have heq : bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ)) =
          (bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) - (L_f - L_H)) -
          (bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ)) - (L_f - L_H)) := by ring
      rw [heq]
      linarith [norm_sub_le (bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) - (L_f - L_H))
        (bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ)) - (L_f - L_H))]
    have hz₁ : (r₁ : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 :=
      ofReal_mul_coe_circle_mem_ball hr₁_01.1.le hr₁_01.2 ζ
    have hz₂ : (r₂ : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 :=
      ofReal_mul_coe_circle_mem_ball hr₂_01.1.le hr₂_01.2 ζ
    have hR₁ : ‖bcfZeroExtend R.1 ((r₁ : ℂ) * (ζ : ℂ))‖ ≤ q * q ^ n₀ :=
      (norm_bcfZeroExtend_le_norm R _).trans hR_norm
    have hR₂ : ‖bcfZeroExtend R.1 ((r₂ : ℂ) * (ζ : ℂ))‖ ≤ q * q ^ n₀ :=
      (norm_bcfZeroExtend_le_norm R _).trans hR_norm
    have hmain_ge : w n₀ * c₀ ≤
        ‖bcfZeroExtend ((w n₀ : ℂ) • g n₀).1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend ((w n₀ : ℂ) • g n₀).1 ((r₂ : ℂ) * (ζ : ℂ))‖ := by
      rw [bcfZeroExtend_smul_of_mem _ _ hz₁, bcfZeroExtend_smul_of_mem _ _ hz₂, ← mul_sub,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg n₀)]
      exact mul_le_mul_of_nonneg_left hosc (hw_nonneg n₀)
    have htri :
        ‖bcfZeroExtend ((w n₀ : ℂ) • g n₀).1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend ((w n₀ : ℂ) • g n₀).1 ((r₂ : ℂ) * (ζ : ℂ))‖ ≤
        ‖bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ))‖ +
        ‖bcfZeroExtend R.1 ((r₁ : ℂ) * (ζ : ℂ))‖ +
        ‖bcfZeroExtend R.1 ((r₂ : ℂ) * (ζ : ℂ))‖ := by
      have heq : bcfZeroExtend ((w n₀ : ℂ) • g n₀).1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend ((w n₀ : ℂ) • g n₀).1 ((r₂ : ℂ) * (ζ : ℂ)) =
          (bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) -
            bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ))) -
          bcfZeroExtend R.1 ((r₁ : ℂ) * (ζ : ℂ)) +
          bcfZeroExtend R.1 ((r₂ : ℂ) * (ζ : ℂ)) := by
        dsimp only [T]
        rw [bcfZeroExtend_add_of_mem _ _ hz₁, bcfZeroExtend_add_of_mem _ _ hz₂]
        ring
      rw [heq]
      have h1 := norm_add_le
        ((bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ))) -
          bcfZeroExtend R.1 ((r₁ : ℂ) * (ζ : ℂ)))
        (bcfZeroExtend R.1 ((r₂ : ℂ) * (ζ : ℂ)))
      have h2 := norm_sub_le
        (bcfZeroExtend T.1 ((r₁ : ℂ) * (ζ : ℂ)) -
          bcfZeroExtend T.1 ((r₂ : ℂ) * (ζ : ℂ)))
        (bcfZeroExtend R.1 ((r₁ : ℂ) * (ζ : ℂ)))
      linarith
    have hqn_pos : 0 < q ^ n₀ := pow_pos hq_pos n₀
    have hcqn_pos : 0 < c₀ * q ^ n₀ := mul_pos hc₀_pos hqn_pos
    have hlow : (3 / 4) * (c₀ * q ^ n₀) ≤ w n₀ * c₀ := by
      have h1q : 3 / 4 ≤ 1 - q := by linarith
      have hm := mul_le_mul_of_nonneg_right h1q hcqn_pos.le
      dsimp only [w]
      linarith [show (1 - q) * (c₀ * q ^ n₀) = (1 - q) * q ^ n₀ * c₀ by ring]
    have hupp : 2 * ε + q * q ^ n₀ + q * q ^ n₀ ≤ (1 / 2) * (c₀ * q ^ n₀) := by
      have hqm : q * q ^ n₀ ≤ (c₀ / 8) * q ^ n₀ :=
        mul_le_mul_of_nonneg_right hq_le_c0 hqn_pos.le
      dsimp only [ε]
      linarith [show (c₀ / 8) * q ^ n₀ = (1 / 8) * (c₀ * q ^ n₀) by ring]
    linarith
  · intro ζ hζ
    have hζn : ∀ n : ℕ, ζ ∈ (F n)ᶜ := fun n hn ↦ hζ (mem_iUnion.mpr ⟨n, hn⟩)
    choose L hL using fun n ↦ hasSomeCircleUnrestrictedLimitAt_iff.mp (hg_unr n ζ (hζn n))
    refine hasSomeCircleUnrestrictedLimitAt_iff.mpr
      ⟨∑' n : ℕ, (w n : ℂ) * L n, hasCircleUnrestrictedLimitAt_tendsto_iff.mpr ?_⟩
    have htend : Tendsto (fun z : ℂ ↦ ∑' n : ℕ, (w n : ℂ) * bcfZeroExtend (g n).1 z)
        (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 (∑' n : ℕ, (w n : ℂ) * L n)) := by
      refine tendsto_tsum_of_dominated_convergence hw_sum.summable
        (fun n ↦ (hasCircleUnrestrictedLimitAt_tendsto_iff.mp (hL n)).const_mul _) ?_
      filter_upwards [self_mem_nhdsWithin] with z _ n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg n)]
      exact mul_le_of_le_one_right (hw_nonneg n)
        ((norm_bcfZeroExtend_le_norm (g n) z).trans (hg_norm n))
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [bcfZeroExtend_of_mem _ hz]
    dsimp only [f]
    rw [coe_tsum_hInfty_apply hS_sum ⟨z, hz⟩]
    refine tsum_congr fun n ↦ ?_
    rw [← bcfZeroExtend_of_mem _ hz, bcfZeroExtend_smul_of_mem _ _ hz]

/-- **Theorem C** (`arXiv:2110.10297`, Section 1): for a subset `E` of the unit circle `T`, there
exists a function `f ∈ H^\infty(\Delta)` which has no radial limits on `E` and has an unrestricted
limit at each point of `T \ E` if and only if `E` is an $F_\sigma$ set of Lebesgue measure zero. -/
theorem theorem_C (E : Set Circle) :
    (∃ f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1), HasBoundaryBehaviorOn f E) ↔
    Descriptive.IsBoldfaceSigma0 2 E ∧ circleLebesgueMeasure E = 0 := by
  refine ⟨fun ⟨f, hbeh⟩ ↦ danielyan_hInfty_necessity hbeh, fun ⟨hfs, hnull⟩ ↦ ?_⟩
  obtain ⟨f, _, hbeh⟩ := danielyan_hInfty_sufficiency hfs hnull
  exact ⟨f, hbeh⟩

/-- **Lohwater–Piranian Corollary** (`arXiv:2110.10297`, Section 1): for every $F_\sigma$ subset
`E` of the unit circle `T` of Lebesgue measure zero, there exists `f ∈ H^\infty(\Delta)` having
radial limits nowhere on `E` and everywhere on `T \ E`. -/
theorem lohwater_piranian_corollary {E : Set Circle}
    (hE_fsigma : Descriptive.IsBoldfaceSigma0 2 E)
    (hE_null : circleLebesgueMeasure E = 0) :
    ∃ f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      (∀ ζ ∈ E, ¬ HasSomeCircleRadialLimitAt f ζ) ∧
      (∀ ζ ∈ Eᶜ, HasSomeCircleRadialLimitAt f ζ) := by
  obtain ⟨f, _, hbeh⟩ := danielyan_hInfty_sufficiency hE_fsigma hE_null
  obtain ⟨hno, hunr⟩ := hasBoundaryBehaviorOn_iff.mp hbeh
  exact ⟨f, hno, fun ζ hζ ↦ (hunr ζ hζ).hasSomeCircleRadialLimitAt⟩

end Papers.arxiv_2110_10297

end
