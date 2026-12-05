module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2104_06497.GraneroOptimality
public import Papers.arxiv_2104_06497.ShrinkingCore
public import Papers.arxiv_2104_06497.SummingBases

import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Quantification of Shrinking Bases: James Space Example and Unconditional Bound

This module completes Section 3 (`\section{Quantification of shrinking bases}`) of Chen, Kania,
and Ruan, *Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and re-exports
`Papers.«arxiv-2104.06497».ShrinkingCore`, `Papers.«arxiv-2104.06497».GraneroOptimality`, and
`Papers.«arxiv-2104.06497».SummingBases`:

1. **James space summing basis (Example 3.2(3), `\label{1:ex3}`)**:
   `shrinkingModulus_james_summingBasis` proves `shrinkingModulus JamesSpace.summingBasis = 1`
   on the quasi-reflexive James space `SequenceSpace.JamesSpace ℝ 2`.
2. **Unconditional `ℓ_1`-embedding bound (Theorem 3.5, `\label{2.3}`)**:
   `shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one` proves
   `sh(b) ≤ K_u α_{ℓ_1}(X)` for every unconditional Schauder basis `b` of a real Banach space
   `X` via block-sign multipliers.

## Main declarations

* `Papers.«arxiv-2104.06497».shrinkingModulus_james_summingBasis`:
  exact evaluation `shrinkingModulus JamesSpace.summingBasis = 1`.
* `Papers.«arxiv-2104.06497».shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one`:
  quantitative bound `shrinkingModulus b.toSchauderBasis ≤ b.unconditionalConstant *
  isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X` for unconditional bases `b` of real Banach spaces.

## Source correspondence

* `arXiv:2104.06497v1`, Section 3, Example 3.2(3) (`\label{1:ex3}`):
  `shrinkingModulus_james_summingBasis`.
* `arXiv:2104.06497v1`, Section 3, Theorem 3.5 (`\label{2.3}`):
  `shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal Papers.arxiv_2104_06497 lp

/-! ### Example 3.2(3): Summing Basis of the James Space -/

section JamesExample

/-- The summing basis `JamesSpace.summingBasis` of `SequenceSpace.JamesSpace ℝ 2` has
shrinking modulus `1`. -/
theorem shrinkingModulus_james_summingBasis :
    shrinkingModulus JamesSpace.summingBasis = 1 := by
  refine le_antisymm (shrinkingModulus_le_one JamesSpace.summingBasis) ?_
  let f : StrongDual ℝ (SequenceSpace.JamesSpace ℝ 2) :=
    SequenceSpace.JamesSpace.coordCLM ℝ 2 0
  have hf_norm : ‖f‖ ≤ 1 := by
    dsimp only [f]
    rw [SequenceSpace.JamesSpace.norm_coordCLM]
  have htail (n : ℕ) : tailDualNorm JamesSpace.summingBasis f n = 1 := by
    refine le_antisymm ((tailDualNorm_le_norm JamesSpace.summingBasis f n).trans hf_norm) ?_
    have hmem : JamesSpace.summingBasis n ∈ tailSpan JamesSpace.summingBasis n := by
      rw [tailSpan_def]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n, show n ≤ n from le_rfl, rfl⟩)
    have hval : (1 : ℝ) =
        ‖(f.comp (tailSpan JamesSpace.summingBasis n).subtypeL)
          ⟨JamesSpace.summingBasis n, hmem⟩‖ := by
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, f,
        SequenceSpace.JamesSpace.coordCLM_apply, JamesSpace.summingBasis_apply,
        JamesSpace.summingVec_apply, Nat.zero_le, ↓reduceIte, norm_one]
    have hnorm :
        ‖(⟨JamesSpace.summingBasis n, hmem⟩ : tailSpan JamesSpace.summingBasis n)‖ ≤ 1 := by
      change ‖JamesSpace.summingBasis n‖ ≤ 1
      rw [JamesSpace.summingBasis_apply, JamesSpace.norm_summingVec]
    calc (1 : ℝ)
        = ‖(f.comp (tailSpan JamesSpace.summingBasis n).subtypeL)
            ⟨JamesSpace.summingBasis n, hmem⟩‖ := hval
      _ ≤ ‖f.comp (tailSpan JamesSpace.summingBasis n).subtypeL‖ *
            ‖(⟨JamesSpace.summingBasis n, hmem⟩ : tailSpan JamesSpace.summingBasis n)‖ :=
          (f.comp (tailSpan JamesSpace.summingBasis n).subtypeL).le_opNorm _
      _ = tailDualNorm JamesSpace.summingBasis f n *
            ‖(⟨JamesSpace.summingBasis n, hmem⟩ : tailSpan JamesSpace.summingBasis n)‖ := by
          rw [tailDualNorm_def]
      _ ≤ tailDualNorm JamesSpace.summingBasis f n * 1 :=
          mul_le_mul_of_nonneg_left hnorm (tailDualNorm_nonneg JamesSpace.summingBasis f n)
      _ = tailDualNorm JamesSpace.summingBasis f n := mul_one _
  have hlim : Filter.limsup (tailDualNorm JamesSpace.summingBasis f) Filter.atTop = 1 := by
    have hfun : tailDualNorm JamesSpace.summingBasis f = fun _ ↦ 1 := funext htail
    rw [hfun, Filter.limsup_const]
  have hf_ball :
      f ∈ Metric.closedBall (0 : StrongDual ℝ (SequenceSpace.JamesSpace ℝ 2)) 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  calc (1 : ℝ) = Filter.limsup (tailDualNorm JamesSpace.summingBasis f) Filter.atTop := hlim.symm
    _ ≤ shrinkingModulus JamesSpace.summingBasis := by
        rw [shrinkingModulus_def]
        exact le_csSup (bddAbove_shrinkingModulus_set JamesSpace.summingBasis) ⟨f, hf_ball, rfl⟩

end JamesExample

/-! ### Theorem 3.5: Unconditional Shrinking Modulus and `ℓ_1` Embedding Bound -/

section TheoremThreeFive

section Helpers

private def blockSign (q : ℕ → ℕ) (a : ℕ → ℝ) (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  let θ_fun : ℕ → ℝ := fun i ↦
    ∏ n ∈ Finset.range m,
      if q n ≤ i ∧ i < q (n + 1) then (if 0 ≤ a n then 1 else -1) else 1
  ⟨θ_fun, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    have hprod : |θ_fun i| = 1 := by
      dsimp only [θ_fun]
      rw [Finset.abs_prod]
      refine Finset.prod_eq_one fun n _ ↦ ?_
      split_ifs <;> norm_num
    dsimp only
    rw [Real.norm_eq_abs, hprod]⟩⟩

private lemma norm_blockSign_le_one (q : ℕ → ℕ) (a : ℕ → ℝ) (m : ℕ) :
    ‖blockSign q a m‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
  change ‖∏ n ∈ Finset.range m,
    if q n ≤ i ∧ i < q (n + 1) then (if 0 ≤ a n then (1 : ℝ) else -1) else 1‖ ≤ 1
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine (Finset.prod_eq_one fun n _ ↦ ?_).le
  split_ifs <;> norm_num

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (b : UnconditionalSchauderBasis ℕ ℝ X)

private lemma exists_block_of_lt_shrinkingModulus {f : StrongDual ℝ X} {c : ℝ} (hc0 : 0 < c)
    (hf : c < Filter.limsup (tailDualNorm b.toSchauderBasis f) Filter.atTop) (N : ℕ) :
    ∃ M > N, ∃ u ∈ Submodule.span ℝ (b '' (Finset.Ico N M : Set ℕ)), ‖u‖ ≤ 1 ∧ c < f u := by
  have htail_gt : c < tailDualNorm b.toSchauderBasis f N := by
    have hle : Filter.limsup (tailDualNorm b.toSchauderBasis f) Filter.atTop ≤
        tailDualNorm b.toSchauderBasis f N := by
      have hge : Tendsto (tailDualNorm b.toSchauderBasis f) Filter.atTop
          (𝓝 (Filter.limsup (tailDualNorm b.toSchauderBasis f) Filter.atTop)) := by
        rw [limsup_tailDualNorm_eq_infDist b.toSchauderBasis]
        exact tendsto_tailDualNorm_infDist_coordSpan b.toSchauderBasis f
      refine le_of_tendsto hge ?_
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      exact tailDualNorm_antitone b.toSchauderBasis f hm
    exact hf.trans_le hle
  rw [tailDualNorm_def] at htail_gt
  have hex_z : ∃ z : tailSpan b.toSchauderBasis N,
      c * ‖z‖ < ‖(f.comp (tailSpan b.toSchauderBasis N).subtypeL) z‖ := by
    by_contra! hle
    exact not_le_of_gt htail_gt (ContinuousLinearMap.opNorm_le_bound _ hc0.le hle)
  obtain ⟨z, hz⟩ := hex_z
  have hz_pos : 0 < ‖z‖ := by
    by_contra hz0
    have hzn : ‖z‖ = 0 := le_antisymm (not_lt.mp hz0) (norm_nonneg z)
    have hz_zero : z = 0 := norm_eq_zero.mp hzn
    rw [hz_zero, map_zero, norm_zero, mul_zero] at hz
    rw [norm_zero] at hz
    exact lt_irrefl (0 : ℝ) hz
  let y₁ : tailSpan b.toSchauderBasis N := (‖z‖)⁻¹ • z
  have hy₁_norm : ‖y₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
      inv_mul_cancel₀ hz_pos.ne']
  have hy₁_gt : c < |f (y₁ : X)| := by
    have hscale : ‖(f.comp (tailSpan b.toSchauderBasis N).subtypeL) y₁‖ =
        (‖z‖)⁻¹ * ‖(f.comp (tailSpan b.toSchauderBasis N).subtypeL) z‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos)]
    have hlt1 : c < ‖(f.comp (tailSpan b.toSchauderBasis N).subtypeL) y₁‖ := by
      rw [hscale, lt_inv_mul_iff₀ hz_pos]
      simpa only [mul_comm] using hz
    simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Real.norm_eq_abs]
      using hlt1
  have hfy₁_pos : 0 < |f (y₁ : X)| := hc0.trans hy₁_gt
  let t : ℝ := (1 + c / |f (y₁ : X)|) / 2
  have ht_pos : 0 < t := by
    have hdiv_pos : 0 < c / |f (y₁ : X)| := div_pos hc0 hfy₁_pos
    dsimp only [t]; linarith
  have ht_lt_one : t < 1 := by
    have hdiv_lt : c / |f (y₁ : X)| < 1 := (div_lt_one hfy₁_pos).mpr hy₁_gt
    dsimp only [t]; linarith
  have htc_gt : c < t * |f (y₁ : X)| := by
    have hprod : t * |f (y₁ : X)| = (|f (y₁ : X)| + c) / 2 := by
      dsimp only [t]
      field_simp [hfy₁_pos.ne']
    linarith
  let y : X := t • (y₁ : X)
  have hy_mem : y ∈ tailSpan b.toSchauderBasis N :=
    (tailSpan b.toSchauderBasis N).smul_mem t y₁.2
  have hy_norm_lt : ‖y‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, Submodule.norm_coe, hy₁_norm, mul_one]
    exact ht_lt_one
  have hy_f_gt : c < |f y| := by
    simpa only [y, map_smul, smul_eq_mul, abs_mul, abs_of_pos ht_pos] using htc_gt
  let δ : ℝ := min (1 - ‖y‖) ((|f y| - c) / (‖f‖ + 1))
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr hy_norm_lt) (div_pos (sub_pos.mpr hy_f_gt) (by positivity))
  rw [tailSpan_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hy_mem
  obtain ⟨w, hw_span, hwy⟩ := hy_mem δ hδ_pos
  have hw_norm : ‖w‖ ≤ 1 := by
    have hdist : ‖w - y‖ < 1 - ‖y‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hwy.trans_le (min_le_left _ _)
    calc ‖w‖ = ‖y + (w - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖w - y‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hw_f_gt : c < |f w| := by
    have hdist : ‖y - w‖ < (|f y| - c) / (‖f‖ + 1) := by
      rw [← dist_eq_norm]
      exact hwy.trans_le (min_le_right _ _)
    have hdiff : |f y| - |f w| ≤ ‖f‖ * ‖y - w‖ := by
      calc |f y| - |f w| ≤ |f y - f w| := abs_sub_abs_le_abs_sub _ _
        _ = ‖f (y - w)‖ := by rw [← map_sub, Real.norm_eq_abs]
        _ ≤ ‖f‖ * ‖y - w‖ := f.le_opNorm _
    have hmul : ‖f‖ * ‖y - w‖ < |f y| - c := by
      have h1 : ‖f‖ * ‖y - w‖ ≤ ‖f‖ * ((|f y| - c) / (‖f‖ + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le (norm_nonneg f)
      have h2 :
          ‖f‖ * ((|f y| - c) / (‖f‖ + 1)) < (‖f‖ + 1) * ((|f y| - c) / (‖f‖ + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one ‖f‖) (div_pos (sub_pos.mpr hy_f_gt) (by positivity))
      have h3 : (‖f‖ + 1) * ((|f y| - c) / (‖f‖ + 1)) = |f y| - c := by
        have hne : (‖f‖ + 1) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    linarith
  have hw_span' : w ∈ Submodule.span ℝ (b '' {i : ℕ | N ≤ i}) := by
    rw [SetLike.mem_coe, UnconditionalSchauderBasis.coe_toSchauderBasis] at hw_span
    exact hw_span
  have hex_u : ∃ u ∈ Submodule.span ℝ (b '' {i : ℕ | N ≤ i}), ‖u‖ ≤ 1 ∧ c < f u := by
    rcases le_or_gt 0 (f w) with hfw | hfw
    · refine ⟨w, hw_span', hw_norm, ?_⟩
      rwa [abs_of_nonneg hfw] at hw_f_gt
    · refine ⟨-w, Submodule.neg_mem _ hw_span', by simpa only [norm_neg] using hw_norm, ?_⟩
      rw [map_neg]
      rwa [abs_of_neg hfw] at hw_f_gt
  obtain ⟨u, hu_span, hu_norm, hu_f⟩ := hex_u
  have hfin_span : ∀ x ∈ Submodule.span ℝ (b '' {i : ℕ | N ≤ i}),
      ∃ M > N, x ∈ Submodule.span ℝ (b '' (Finset.Ico N M : Set ℕ)) := by
    intro x hx_span
    induction hx_span using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, hi, rfl⟩
      have hNi : N ≤ i := hi
      refine ⟨i + 1, by omega, Submodule.subset_span ⟨i, ?_, rfl⟩⟩
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    | zero =>
      exact ⟨N + 1, Nat.lt_succ_self N, Submodule.zero_mem _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨M₁, hM₁, hu₁⟩ := ih₁
      obtain ⟨M₂, hM₂, hu₂⟩ := ih₂
      have hsub₁ : (Finset.Ico N M₁ : Set ℕ) ⊆ (Finset.Ico N (max M₁ M₂) : Set ℕ) :=
        Finset.coe_subset.mpr (Finset.Ico_subset_Ico_right (le_max_left M₁ M₂))
      have hsub₂ : (Finset.Ico N M₂ : Set ℕ) ⊆ (Finset.Ico N (max M₁ M₂) : Set ℕ) :=
        Finset.coe_subset.mpr (Finset.Ico_subset_Ico_right (le_max_right M₁ M₂))
      refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left M₁ M₂), Submodule.add_mem _
        (Submodule.span_mono (Set.image_mono hsub₁) hu₁)
        (Submodule.span_mono (Set.image_mono hsub₂) hu₂)⟩
    | smul r _ _ ih =>
      obtain ⟨M, hM, hx⟩ := ih
      exact ⟨M, hM, Submodule.smul_mem _ r hx⟩
  obtain ⟨M, hM, hu_Ico⟩ := hfin_span u hu_span
  exact ⟨M, hM, u, hu_Ico, hu_norm, hu_f⟩

private lemma multiplier_blockSign_eq_smul_of_mem_span_Ico [CompleteSpace X]
    {q : ℕ → ℕ} (hq : StrictMono q) (a : ℕ → ℝ) (m : ℕ) {n₀ : ℕ} (hn₀ : n₀ < m) {u : X}
    (hu : u ∈ Submodule.span ℝ (b '' (Finset.Ico (q n₀) (q (n₀ + 1)) : Set ℕ))) :
    b.multiplier (blockSign q a m) u = (if 0 ≤ a n₀ then (1 : ℝ) else -1) • u := by
  have hθ_on (i : ℕ) (hi : i ∈ Finset.Ico (q n₀) (q (n₀ + 1))) :
      blockSign q a m i = if 0 ≤ a n₀ then 1 else -1 := by
    rw [Finset.mem_Ico] at hi
    change (∏ n ∈ Finset.range m,
      if q n ≤ i ∧ i < q (n + 1) then (if 0 ≤ a n then 1 else -1) else 1) = _
    rw [Finset.prod_eq_single n₀]
    · simp only [hi.1, hi.2, and_self, ↓reduceIte]
    · intro n _ hne
      have hnot : ¬(q n ≤ i ∧ i < q (n + 1)) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : q (n + 1) ≤ q n₀ := hq.monotone (Nat.succ_le_of_lt hlt)
          omega
        · have hle : q (n₀ + 1) ≤ q n := hq.monotone (Nat.succ_le_of_lt hgt)
          omega
      simp [hnot]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hn₀)).elim
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨i, hi, rfl⟩
    rw [b.multiplier_apply_basis, hθ_on i (Finset.mem_coe.mp hi)]
  | zero => simp
  | add x y _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, smul_add]
  | smul r x _ ih => rw [map_smul, ih, smul_comm]

end Helpers

/-- For a real Banach space `X` with an unconditional Schauder basis `b`,
`shrinkingModulus b.toSchauderBasis ≤ b.unconditionalConstant * α_{ℓ_1}(X)`. -/
theorem shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) :
    shrinkingModulus b.toSchauderBasis ≤
      b.unconditionalConstant * isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  by_contra! hlt
  set sh : ℝ := shrinkingModulus b.toSchauderBasis
  set α : ℝ := isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X
  set Ku : ℝ := b.unconditionalConstant
  have hKu_pos : 0 < Ku := unconditionalConstant_pos b
  have hα0 : 0 ≤ α := isoEmbedMeasure_nonneg
  set c : ℝ := (Ku * α + sh) / 2
  have hc0 : 0 < c := by
    have hmul0 : 0 ≤ Ku * α := mul_nonneg hKu_pos.le hα0
    dsimp only [c]; linarith
  have hc_lt : c < sh := by dsimp only [c]; linarith
  have hne : ((fun f : StrongDual ℝ X ↦
      Filter.limsup (tailDualNorm b.toSchauderBasis f) Filter.atTop) ''
      Metric.closedBall 0 1).Nonempty :=
    ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  dsimp only [sh] at hc_lt
  rw [shrinkingModulus_def] at hc_lt
  obtain ⟨_, ⟨f, hf_ball, rfl⟩, hf_gt⟩ :=
    (lt_csSup_iff (bddAbove_shrinkingModulus_set b.toSchauderBasis) hne).mp hc_lt
  rw [Metric.mem_closedBall, dist_zero_right] at hf_ball
  choose M_next hM_gt u_pick hu_span hu_norm hu_f using
    fun N ↦ exists_block_of_lt_shrinkingModulus b hc0 hf_gt N
  let q : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ M_next prev)
  have hq_succ (n : ℕ) : q n < q (n + 1) := hM_gt (q n)
  have hq_strict : StrictMono q := strictMono_nat_of_lt_succ hq_succ
  let u : ℕ → X := fun n ↦ u_pick (q n)
  have hu_mem (n : ℕ) :
      u n ∈ Submodule.span ℝ (b '' (Finset.Ico (q n) (q (n + 1)) : Set ℕ)) :=
    hu_span (q n)
  have hu_norm_le (n : ℕ) : ‖u n‖ ≤ 1 := hu_norm (q n)
  have hu_f_gt (n : ℕ) : c < f (u n) := hu_f (q n)
  have hsummable (a : lp (fun _ : ℕ ↦ ℝ) 1) : Summable fun n ↦ a n • u n := by
    refine (lp.hasSum_norm_one a).summable.of_norm_bounded fun n ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu_norm_le n)
  let T_lin : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] X :=
    { toFun := fun a ↦ ∑' n, a n • u n
      map_add' := fun a₁ a₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsummable a₁).tsum_add (hsummable a₂)
      map_smul' := fun r a ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsummable a).tsum_const_smul r }
  let T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] X := T_lin.mkContinuous 1 fun a ↦ by
    rw [one_mul]
    exact tsum_of_norm_bounded (lp.hasSum_norm_one a) fun n ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hu_norm_le n)
  have hT_norm : ‖T‖ ≤ 1 := T_lin.mkContinuous_norm_le zero_le_one _
  have hpart (a : lp (fun _ : ℕ ↦ ℝ) 1) (m : ℕ) :
      c * ∑ n ∈ Finset.range m, |a n| ≤ Ku * ‖∑ n ∈ Finset.range m, a n • u n‖ := by
    let θ : lp (fun _ : ℕ ↦ ℝ) ∞ := blockSign q (⇑a) m
    have hθ_norm : ‖θ‖ ≤ 1 := norm_blockSign_le_one q (⇑a) m
    have hmult_sum : b.multiplier θ (∑ n ∈ Finset.range m, a n • u n) =
        ∑ n ∈ Finset.range m, |a n| • u n := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [map_smul, multiplier_blockSign_eq_smul_of_mem_span_Ico b hq_strict (⇑a) m
        (Finset.mem_range.mp hn) (hu_mem n), smul_smul]
      congr 1
      by_cases han : 0 ≤ a n
      · simp [han, abs_of_nonneg han]
      · have han' : a n < 0 := lt_of_not_ge han
        simp [han, abs_of_neg han']
    have h1 : c * ∑ n ∈ Finset.range m, |a n| ≤ f (∑ n ∈ Finset.range m, |a n| • u n) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm c |a n|]
      exact mul_le_mul_of_nonneg_left (hu_f_gt n).le (abs_nonneg _)
    have h2 : f (∑ n ∈ Finset.range m, |a n| • u n) ≤ ‖∑ n ∈ Finset.range m, |a n| • u n‖ :=
      (le_abs_self _).trans ((f.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hf_ball (norm_nonneg _)).trans_eq (one_mul _)))
    have h3 : ‖∑ n ∈ Finset.range m, |a n| • u n‖ ≤
        Ku * ‖∑ n ∈ Finset.range m, a n • u n‖ := by
      rw [← hmult_sum]
      calc ‖b.multiplier θ (∑ n ∈ Finset.range m, a n • u n)‖
          ≤ Ku * ‖θ‖ * ‖∑ n ∈ Finset.range m, a n • u n‖ :=
            norm_multiplier_apply_le_unconditionalConstant b θ _
        _ ≤ Ku * 1 * ‖∑ n ∈ Finset.range m, a n • u n‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hθ_norm hKu_pos.le) (norm_nonneg _)
        _ = Ku * ‖∑ n ∈ Finset.range m, a n • u n‖ := by rw [mul_one]
    exact h1.trans (h2.trans h3)
  have hT_low (a : lp (fun _ : ℕ ↦ ℝ) 1) : (c / Ku) * ‖a‖ ≤ ‖T a‖ := by
    have ha_abs : HasSum (fun n ↦ |a n|) ‖a‖ := by
      simpa only [Real.norm_eq_abs] using lp.hasSum_norm_one a
    have hlim_le : c * ‖a‖ ≤ Ku * ‖T a‖ :=
      le_of_tendsto_of_tendsto (ha_abs.tendsto_sum_nat.const_mul c)
        ((hsummable a).hasSum.tendsto_sum_nat.norm.const_mul Ku) (Eventually.of_forall (hpart a))
    rw [div_mul_eq_mul_div, div_le_iff₀ hKu_pos]
    linarith
  have hcKu_le : c / Ku ≤ α :=
    le_isoEmbedMeasure_of_op_bounds T hT_norm (div_pos hc0 hKu_pos) hT_low
  have hc_le : c ≤ Ku * α := (div_le_iff₀ hKu_pos).mp hcKu_le |>.trans_eq (mul_comm α Ku)
  dsimp only [c] at hc_le
  linarith

end TheoremThreeFive

end

end Papers.arxiv_2104_06497
