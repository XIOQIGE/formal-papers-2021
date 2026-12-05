module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2109_01968.ConditionalSlice
public import Papers.arxiv_2109_01968.StabilizationEntropy
public import Papers.arxiv_2109_01968.VolumeGrowth

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dyadic Lower-Envelope Approximation and Monotone Convergence for Partial Jacobians

This module formalizes the dyadic simple-function lower-envelope approximation and Beppo Levi
monotone convergence step (`arXiv:2109.01968v1`, Section IV-B, lines 521--526), bounding the
lower Lebesgue integral of the shifted logarithmic partial Jacobian determinant
`Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1| - Real.logb 2 (min c (1 / 2))`
with respect to `(coordMarginal Q).prod ν` by `channelCapacity 𝓜 - Real.logb 2 (min c (1 / 2))`.

## Main declarations

- `lintegral_logb_partialJacobianDet_sub_le`: upper bound on the lower Lebesgue integral of the
  shifted nonnegative logarithmic partial Jacobian determinant over `(Fin N → ℝ) × W` obtained by
  refining dyadic cubes `dyadicBox` and applying monotone convergence (`lintegral_iSup`) over
  bounded exhausting hypercubes `[-K, K]^N`.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`),
Section IV-B, Proof of Theorem `\ref{NewTheorem1}` (lines 521--526):
- Simple-function approximation and monotone convergence over exhausting cubes:
  `lintegral_logb_partialJacobianDet_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2109_01968

/-! ### Dyadic refinement and `sInf` commutation helpers -/

section MonotoneConvergenceBound

private lemma dyadicIcc_subset_div_two (K n : ℕ) (j : Fin (2 ^ (n + 1))) :
    dyadicIcc K (n + 1) j ⊆
      dyadicIcc K n ⟨(j : ℕ) / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩ := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have h2n1_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos zero_lt_two (n + 1)
  have hstep_nonneg : 0 ≤ 2 * (K : ℝ) / (2 : ℝ) ^ n := by positivity
  have hstep1_nonneg : 0 ≤ 2 * (K : ℝ) / (2 : ℝ) ^ (n + 1) := by positivity
  let q : ℕ := (j : ℕ) / 2
  have hj_lt_bound : (j : ℕ) < 2 * 2 ^ n := by
    calc
      (j : ℕ) < 2 ^ (n + 1) := j.2
      _ = 2 * 2 ^ n := pow_succ' 2 n
  have hq_le : 2 * q ≤ (j : ℕ) := Nat.mul_div_le (j : ℕ) 2
  have hj_lt_q : (j : ℕ) < 2 * (q + 1) := by omega
  have hlow : -(K : ℝ) + (q : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n) ≤
      -(K : ℝ) + (j : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) := by
    have h2q : (2 : ℝ) * (q : ℝ) ≤ (j : ℝ) := by exact_mod_cast hq_le
    have hmul : (q : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n) ≤
        (j : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) := by
      calc
        (q : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n)
            = ((2 : ℝ) * (q : ℝ)) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) := by
              rw [pow_succ]; field_simp [h2n_pos.ne']
        _ ≤ (j : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right h2q hstep1_nonneg
    linarith
  have hhigh_le : -(K : ℝ) + ((j : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) ≤
      -(K : ℝ) + ((q : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * ((q : ℝ) + 1) := by exact_mod_cast hj_lt_q
    have hmul : ((j : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) ≤
        ((q : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) := by
      calc
        ((j : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1))
            ≤ (2 * ((q : ℝ) + 1)) * (2 * (K : ℝ) / (2 : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right hj1 hstep1_nonneg
        _ = ((q : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) := by
              rw [pow_succ]; field_simp [h2n_pos.ne']
    linarith
  intro x hx
  rw [dyadicIcc_def] at hx ⊢
  split_ifs at hx ⊢ with h1 h2 h2
  · exact ⟨hlow.trans hx.1, hx.2⟩
  · refine ⟨hlow.trans hx.1, ?_⟩
    have hq1 : ((q : ℝ) + 1) = (2 : ℝ) ^ n := by exact_mod_cast h1
    have htop : -(K : ℝ) + ((q : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) = (K : ℝ) := by
      rw [hq1, mul_div_cancel₀ _ h2n_pos.ne']
      ring
    linarith [hx.2, hhigh_le, htop]
  · refine ⟨hlow.trans hx.1, ?_⟩
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    have hq1_lt : q + 1 < 2 ^ n := by
      dsimp only [q] at h1 ⊢
      omega
    by_cases hK0 : K = 0
    · subst hK0
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, neg_zero] at hx
      linarith [hx.1, hx.2]
    · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hstep_pos : 0 < 2 * (K : ℝ) / (2 : ℝ) ^ n := by positivity
      have hq1_real : ((q : ℝ) + 1) < (2 : ℝ) ^ n := by exact_mod_cast hq1_lt
      have hmul : ((q : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) <
          (2 : ℝ) ^ n * (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
        mul_lt_mul_of_pos_right hq1_real hstep_pos
      rw [mul_div_cancel₀ _ h2n_pos.ne'] at hmul
      dsimp only [q] at hhigh_le hmul
      linarith [hx.2, hhigh_le, hmul]
  · exact ⟨hlow.trans hx.1, lt_of_lt_of_le hx.2 hhigh_le⟩

private lemma dyadicBox_subset_div_two (m K n : ℕ) (α : Fin m → Fin (2 ^ (n + 1))) :
    dyadicBox m K (n + 1) α ⊆
      dyadicBox m K n (fun r ↦ ⟨(α r : ℕ) / 2,
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact (α r).2)⟩) :=
  fun _ hx r _ ↦ dyadicIcc_subset_div_two K n (α r) (hx r trivial)

private lemma logb2_csInf_eq {S : Set ℝ} (hS_ne : S.Nonempty) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hS_low : ∀ s ∈ S, c₀ ≤ s) :
    Real.logb 2 (sInf S) = sInf ((Real.logb 2) '' S) := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hbdd_S : BddBelow S := ⟨c₀, fun s hs ↦ hS_low s hs⟩
  have hS_pos : 0 < sInf S := hc₀.trans_le (le_csInf hS_ne hS_low)
  have hbdd_log : BddBelow ((Real.logb 2) '' S) := by
    refine ⟨Real.logb 2 c₀, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Real.logb_le_logb_of_le hb2 hc₀ (hS_low s hs)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Real.logb_le_logb_of_le hb2 hS_pos (csInf_le hbdd_S hs)
  · let L := sInf ((Real.logb 2) '' S)
    have hL_le : (2 : ℝ) ^ L ≤ sInf S := by
      refine le_csInf hS_ne fun s hs ↦ ?_
      have hlog_le : L ≤ Real.logb 2 s := csInf_le hbdd_log ⟨s, hs, rfl⟩
      calc
        (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (Real.logb 2 s) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le
        _ = s := Real.rpow_logb zero_lt_two (by norm_num) (hc₀.trans_le (hS_low s hs))
    calc
      L = Real.logb 2 ((2 : ℝ) ^ L) :=
          (Real.logb_rpow zero_lt_two (by norm_num)).symm
      _ ≤ Real.logb 2 (sInf S) :=
          Real.logb_le_logb_of_le hb2 (Real.rpow_pos_of_pos zero_lt_two L) hL_le

private lemma csInf_prod_image {α β : Type*} {A : Set α} {B : Set β}
    (hA : A.Nonempty) (hB : B.Nonempty) (u : α → β → ℝ) {c₀ : ℝ}
    (hu_low : ∀ a ∈ A, ∀ b ∈ B, c₀ ≤ u a b) :
    sInf ((fun ab : α × β ↦ u ab.1 ab.2) '' (A ×ˢ B)) =
      sInf ((fun b : β ↦ sInf ((fun a : α ↦ u a b) '' A)) '' B) := by
  have hbdd_AB : BddBelow ((fun ab : α × β ↦ u ab.1 ab.2) '' (A ×ˢ B)) := by
    refine ⟨c₀, ?_⟩
    rintro _ ⟨ab, hab, rfl⟩
    exact hu_low ab.1 hab.1 ab.2 hab.2
  have hbdd_A : ∀ b ∈ B, BddBelow ((fun a : α ↦ u a b) '' A) := by
    intro b hb
    refine ⟨c₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hu_low a ha b hb
  have hbdd_B : BddBelow ((fun b : β ↦ sInf ((fun a : α ↦ u a b) '' A)) '' B) := by
    refine ⟨c₀, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact le_csInf (hA.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hu_low a ha b hb)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hB.image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    refine le_csInf (hA.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact csInf_le hbdd_AB ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  · refine le_csInf ((hA.prod hB).image _) ?_
    rintro _ ⟨ab, hab, rfl⟩
    exact (csInf_le hbdd_B ⟨ab.2, hab.2, rfl⟩).trans
      (csInf_le (hbdd_A ab.2 hab.2) ⟨ab.1, hab.1, rfl⟩)

private noncomputable def cellLowerEnv {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (c' : ℝ)
    (A : Set (Fin #p → ℝ)) (B : Set (Fin #(pᶜ) → ℝ)) (w : W) : ℝ :=
  sInf ((fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
    Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)| -
      Real.logb 2 c') '' (A ×ˢ B))

private lemma cellLowerEnv_nonneg {N : ℕ} {W : Type*} {p : Finset (Fin N)}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {c' : ℝ} (hc' : 0 < c')
    (hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {A : Set (Fin #p → ℝ)} {B : Set (Fin #(pᶜ) → ℝ)}
    (hA : A.Nonempty) (hB : B.Nonempty) (w : W) :
    0 ≤ cellLowerEnv p f c' A B w := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  refine le_csInf ((hA.prod hB).image _) ?_
  rintro _ ⟨xy, _, rfl⟩
  have hle := Real.logb_le_logb_of_le hb2 hc' (hc'_det ((coordSplitEquiv p).symm xy) w).le
  linarith

private lemma cellLowerEnv_le {N : ℕ} {W : Type*} {p : Finset (Fin N)}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {c' : ℝ} (hc' : 0 < c')
    (hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {A : Set (Fin #p → ℝ)} {B : Set (Fin #(pᶜ) → ℝ)}
    {x : Fin #p → ℝ} {y : Fin #(pᶜ) → ℝ} (hx : x ∈ A) (hy : y ∈ B) (w : W) :
    cellLowerEnv p f c' A B w ≤
      Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm (x, y))| -
        Real.logb 2 c' := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hbdd : BddBelow ((fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
      Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)| -
        Real.logb 2 c') '' (A ×ˢ B)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨xy, _, rfl⟩
    have hle := Real.logb_le_logb_of_le hb2 hc' (hc'_det ((coordSplitEquiv p).symm xy) w).le
    linarith
  exact csInf_le hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private lemma measurable_cellLowerEnv {N : ℕ} {W : Type*} [MeasurableSpace W]
    (p : Finset (Fin N)) {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (hf : Measurable f) (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    {c' : ℝ} (hc' : 0 < c')
    (hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {A : Set (Fin #p → ℝ)} {B : Set (Fin #(pᶜ) → ℝ)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    Measurable (cellLowerEnv p f c' A B) := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  let S : Set ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) := A ×ˢ B
  have hS_ne : S.Nonempty := hA.prod hB
  obtain ⟨Q_sub, hQ_cnt, hQ_sub, hQ_dense⟩ :
      ∃ Q_sub : Set ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)),
        Q_sub.Countable ∧ Q_sub ⊆ S ∧ S ⊆ closure Q_sub := by
    obtain ⟨D_sub, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥S
    refine ⟨Subtype.val '' D_sub, hD_cnt.image _, Subtype.coe_image_subset S D_sub, ?_⟩
    intro xy hxy
    rw [mem_closure_iff]
    intro U hU hxyU
    have hU_sub : IsOpen ((Subtype.val : ↥S → _) ⁻¹' U) := hU.preimage continuous_subtype_val
    obtain ⟨⟨q, hqS⟩, hqU, hqD⟩ :=
      hD_dense.inter_open_nonempty ((Subtype.val : ↥S → _) ⁻¹' U) hU_sub ⟨⟨xy, hxy⟩, hxyU⟩
    exact ⟨q, hqU, ⟨⟨q, hqS⟩, hqD, rfl⟩⟩
  have hQ_ne : Q_sub.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, closure_empty, subset_empty_iff] at hQ_dense
    exact hS_ne.ne_empty hQ_dense
  let g_eval : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) → W → ℝ := fun xy w ↦
    Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)| -
      Real.logb 2 c'
  have hg_cont : ∀ w : W, Continuous (fun xy ↦ g_eval xy w) := by
    intro w
    have hdet_cont : Continuous (fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
        |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)|) :=
      continuous_abs.comp ((continuous_partialJacobianDet p (hC1 w)).comp
        (coordSplitEquiv p).symm.continuous)
    have hlog_cont : Continuous (fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
        Real.log |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)|) := by
      refine continuous_iff_continuousAt.mpr fun xy ↦ ?_
      have hpos : |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)| ≠ 0 :=
        (hc'.trans (hc'_det ((coordSplitEquiv p).symm xy) w)).ne'
      exact (Real.continuousAt_log hpos).comp_of_eq hdet_cont.continuousAt rfl
    have heq : (fun xy ↦ g_eval xy w) = fun xy ↦
        Real.log |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)| /
          Real.log 2 - Real.logb 2 c' := rfl
    rw [heq]
    exact (hlog_cont.div_const _).sub continuous_const
  have hg_meas : ∀ xy, Measurable (g_eval xy) := by
    intro xy
    have hdet_meas : Measurable (fun w : W ↦
        |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)|) :=
      continuous_abs.measurable.comp ((measurable_partialJacobianDet p hf hC1).comp
        (measurable_const.prodMk measurable_id))
    have heq : g_eval xy = fun w ↦
        Real.log |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)| /
          Real.log 2 - Real.logb 2 c' := rfl
    rw [heq]
    exact ((Real.measurable_log.comp hdet_meas).div_const _).sub measurable_const
  have hcell_eq_dense : ∀ w : W,
      cellLowerEnv p f c' A B w = sInf ((fun xy ↦ g_eval xy w) '' Q_sub) := by
    intro w
    have hbdd_S : BddBelow ((fun xy ↦ g_eval xy w) '' S) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨xy, _, rfl⟩
      have hle := Real.logb_le_logb_of_le hb2 hc' (hc'_det ((coordSplitEquiv p).symm xy) w).le
      linarith
    have hbdd_Q : BddBelow ((fun xy ↦ g_eval xy w) '' Q_sub) :=
      hbdd_S.mono (image_mono hQ_sub)
    refine le_antisymm ?_ ?_
    · refine le_csInf (hQ_ne.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact csInf_le hbdd_S ⟨q, hQ_sub hq, rfl⟩
    · refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨xy, hxy, rfl⟩
      have hclosed : IsClosed {xy' | sInf ((fun xy'' ↦ g_eval xy'' w) '' Q_sub) ≤ g_eval xy' w} :=
        isClosed_le continuous_const (hg_cont w)
      have hsub_cl : closure Q_sub ⊆
          {xy' | sInf ((fun xy'' ↦ g_eval xy'' w) '' Q_sub) ≤ g_eval xy' w} :=
        hclosed.closure_subset_iff.mpr fun q hq ↦ csInf_le hbdd_Q ⟨q, hq, rfl⟩
      exact hsub_cl (hQ_dense hxy)
  refine measurable_of_Ici fun r ↦ ?_
  have hpre_eq : cellLowerEnv p f c' A B ⁻¹' Set.Ici r =
      ⋂ q ∈ Q_sub, g_eval q ⁻¹' Set.Ici r := by
    ext w
    rw [mem_preimage, mem_Ici, hcell_eq_dense w, mem_iInter₂]
    have hbdd_Q : BddBelow ((fun xy ↦ g_eval xy w) '' Q_sub) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨xy, _, rfl⟩
      have hle := Real.logb_le_logb_of_le hb2 hc' (hc'_det ((coordSplitEquiv p).symm xy) w).le
      linarith
    constructor
    · intro hr q hq
      exact hr.trans (csInf_le hbdd_Q ⟨q, hq, rfl⟩)
    · intro hall
      refine le_csInf (hQ_ne.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hall q hq
  rw [hpre_eq]
  exact MeasurableSet.biInter hQ_cnt fun q _ ↦ measurableSet_Ici.preimage (hg_meas q)

private lemma logb_cellInfDet_sub_eq_sInf_cellLowerEnv {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) {c' : ℝ} (hc' : 0 < c')
    (hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {A : Set (Fin #p → ℝ)} {B : Set (Fin #(pᶜ) → ℝ)} {G : Set W}
    (hA : A.Nonempty) (hB : B.Nonempty) (hG : G.Nonempty) :
    Real.logb 2 (cellInfDet p f A B G) - Real.logb 2 c' =
      sInf ((fun w ↦ cellLowerEnv p f c' A B w) '' G) := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  let ψ_det : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) → W → ℝ := fun xy w ↦
    |partialJacobianDet p (fun z' ↦ f (z', w)) ((coordSplitEquiv p).symm xy)|
  have hcell_eq : cellInfDet p f A B G =
      sInf ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦ ψ_det xyw.1 xyw.2) ''
        ((A ×ˢ B) ×ˢ G)) := by
    rw [cellInfDet_def]
    congr 1
    ext r
    simp only [mem_image, Prod.exists, mem_prod, mem_preimage, ψ_det]
    constructor
    · rintro ⟨z, w, ⟨hz, hw⟩, rfl⟩
      refine ⟨coordProj p z, coordProj pᶜ z, w, ⟨hz, hw⟩, ?_⟩
      have hsymm : (coordSplitEquiv p).symm (coordProj p z, coordProj pᶜ z) = z :=
        (coordSplitEquiv p).symm_apply_apply z
      rw [hsymm]
    · rintro ⟨x, y, w, ⟨⟨hx, hy⟩, hw⟩, rfl⟩
      refine ⟨(coordSplitEquiv p).symm (x, y), w, ⟨?_, hw⟩, rfl⟩
      simpa [coordSplitEquiv_apply] using ⟨hx, hy⟩
  have hlog_eq : Real.logb 2 (cellInfDet p f A B G) =
      sInf ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
        Real.logb 2 (ψ_det xyw.1 xyw.2)) '' ((A ×ˢ B) ×ˢ G)) := by
    rw [hcell_eq, logb2_csInf_eq (((hA.prod hB).prod hG).image _) hc'
      (by rintro _ ⟨xyw, _, rfl⟩; exact (hc'_det ((coordSplitEquiv p).symm xyw.1) xyw.2).le),
      ← image_comp]
    rfl
  have hsub_eq : Real.logb 2 (cellInfDet p f A B G) - Real.logb 2 c' =
      sInf ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
        Real.logb 2 (ψ_det xyw.1 xyw.2) - Real.logb 2 c') '' ((A ×ˢ B) ×ˢ G)) := by
    rw [hlog_eq]
    have hbdd : BddBelow ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
        Real.logb 2 (ψ_det xyw.1 xyw.2)) '' ((A ×ˢ B) ×ˢ G)) := by
      refine ⟨Real.logb 2 c', ?_⟩
      rintro _ ⟨xyw, _, rfl⟩
      exact Real.logb_le_logb_of_le hb2 hc' (hc'_det ((coordSplitEquiv p).symm xyw.1) xyw.2).le
    have hne : ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
        Real.logb 2 (ψ_det xyw.1 xyw.2)) '' ((A ×ˢ B) ×ˢ G)).Nonempty :=
      ((hA.prod hB).prod hG).image _
    have hshift :
        (fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
          Real.logb 2 (ψ_det xyw.1 xyw.2) - Real.logb 2 c') '' ((A ×ˢ B) ×ˢ G) =
        (fun r ↦ r - Real.logb 2 c') ''
          ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
            Real.logb 2 (ψ_det xyw.1 xyw.2)) '' ((A ×ˢ B) ×ˢ G)) := by
      rw [← image_comp]; rfl
    rw [hshift]
    refine le_antisymm ?_ ?_
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact sub_le_sub_right (csInf_le hbdd hr) _
    · rw [le_sub_iff_add_le]
      refine le_csInf hne fun r hr ↦ ?_
      rw [← le_sub_iff_add_le]
      have hbdd2 : BddBelow ((fun r' ↦ r' - Real.logb 2 c') ''
          ((fun xyw : ((Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) × W ↦
            Real.logb 2 (ψ_det xyw.1 xyw.2)) '' ((A ×ˢ B) ×ˢ G))) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨r', ⟨xyw, _, rfl⟩, rfl⟩
        have hle := Real.logb_le_logb_of_le hb2 hc'
          (hc'_det ((coordSplitEquiv p).symm xyw.1) xyw.2).le
        dsimp only [ψ_det]
        linarith
      exact csInf_le hbdd2 ⟨r, hr, rfl⟩
  rw [hsub_eq]
  exact csInf_prod_image (hA.prod hB) hG
    (fun xy w ↦ Real.logb 2 (ψ_det xy w) - Real.logb 2 c') (c₀ := 0)
    (fun xy _ w _ ↦ by
      have hle := Real.logb_le_logb_of_le hb2 hc'
        (hc'_det ((coordSplitEquiv p).symm xy) w).le
      dsimp only [ψ_det]
      linarith)

private lemma finset_sum_mul_iSup_le_iSup_sum {ι : Type} (s : Finset ι) (a : ι → ℝ≥0∞)
    (u : ι → ℕ → ℝ≥0∞) (hu : ∀ i ∈ s, Monotone (u i)) :
    (∑ i ∈ s, a i * ⨆ L, u i L) ≤ ⨆ L, ∑ i ∈ s, a i * u i L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [ENNReal.mul_iSup]
    refine (add_le_add_right (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) _).trans ?_
    rw [ENNReal.iSup_add]
    refine iSup_le fun L₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun L₂ ↦ le_iSup_of_le (max L₁ L₂) ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hu x (Finset.mem_insert_self x s) (le_max_left L₁ L₂)) zero_le)
      (Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left
          (hu i (Finset.mem_insert_of_mem hi) (le_max_right L₁ L₂)) zero_le)

private lemma lintegral_cellLowerEnv_le_of_finite_partition {N : ℕ} {W : Type*}
    [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {Q₀ : Measure (Fin N → ℝ)}
    (p : Finset (Fin N)) {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (hf : Measurable f) (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    {c' : ℝ} (hc' : 0 < c')
    (hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    {K : ℕ} (hK : 1 ≤ K) (n : ℕ) {C_bound : ℝ}
    (hpart : ∀ {f_card : ℕ} {F : Fin f_card → Set W},
      (∀ l, MeasurableSet (F l)) →
      (Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂)) →
      (∀ l, (F l).Nonempty) →
      (⋃ l, F l = Set.univ) →
      ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
        Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β)) *
          ∑ l : Fin f_card,
            ν.real (F l) * (Real.logb 2 (cellInfDet p f (dyadicBox #p K n α)
              (dyadicBox #(pᶜ) K n β) (F l)) - Real.logb 2 c') ≤ C_bound) :
    ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
        ENNReal.ofReal
          (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
          ∫⁻ w, ENNReal.ofReal
            (cellLowerEnv p f c' (dyadicBox #p K n α) (dyadicBox #(pᶜ) K n β) w) ∂ν ≤
      ENNReal.ofReal C_bound := by
  classical
  let Idx := (Fin #p → Fin (2 ^ n)) × (Fin #(pᶜ) → Fin (2 ^ n))
  let φ : Idx → W → ℝ := fun ab w ↦
    cellLowerEnv p f c' (dyadicBox #p K n ab.1) (dyadicBox #(pᶜ) K n ab.2) w
  have hφ_nonneg : ∀ ab w, 0 ≤ φ ab w := fun ab w ↦
    cellLowerEnv_nonneg hc' hc'_det
      (dyadicBox_nonempty #p hK n ab.1) (dyadicBox_nonempty #(pᶜ) hK n ab.2) w
  have hφ_meas : ∀ ab, Measurable (φ ab) := fun ab ↦
    measurable_cellLowerEnv p hf hC1 hc' hc'_det
      (dyadicBox_nonempty #p hK n ab.1) (dyadicBox_nonempty #(pᶜ) hK n ab.2)
  have hM_bound : ∀ M : ℕ, 1 ≤ M →
      ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
          ENNReal.ofReal
            (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
            ∫⁻ w, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν ≤
        ENNReal.ofReal C_bound := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let strip : Idx → ℕ → Set W := fun ab m ↦
      {w : W | (m : ℝ) / (M : ℝ) ≤ φ ab w ∧ φ ab w < ((m + 1 : ℕ) : ℝ) / (M : ℝ)}
    have hstrip_meas : ∀ ab m, MeasurableSet (strip ab m) := fun ab m ↦
      (measurableSet_Ici.preimage (hφ_meas ab)).inter (measurableSet_Iio.preimage (hφ_meas ab))
    have hstrip_disj : ∀ ab, Pairwise (Disjoint on strip ab) := by
      intro ab m₁ m₂ hne
      wlog hlt : m₁ < m₂ generalizing m₁ m₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro w hw₁ hw₂
      have hm1 : ((m₁ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (m₂ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le
      linarith [hw₁.2, hw₂.1]
    have hstrip_union : ∀ ab, (⋃ m : ℕ, strip ab m) = Set.univ := by
      intro ab
      ext w
      simp only [strip, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨⌊φ ab w * (M : ℝ)⌋₊, ?_, ?_⟩
      · rw [div_le_iff₀ hM_pos]
        exact Nat.floor_le (mul_nonneg (hφ_nonneg ab w) hM_pos.le)
      · rw [lt_div_iff₀ hM_pos]
        push_cast
        exact Nat.lt_floor_add_one _
    let wBox : (L : ℕ) → (Idx → Fin (L + 1)) → Set W := fun L γ ↦
      ⋂ ab : Idx, strip ab (γ ab : ℕ)
    let wGood : ℕ → Set W := fun L ↦ ⋃ γ : Idx → Fin (L + 1), wBox L γ
    let wCell : (L : ℕ) → Option (Idx → Fin (L + 1)) → Set W
      | L, some γ => wBox L γ
      | L, none => (wGood L)ᶜ
    have hwBox_meas : ∀ L γ, MeasurableSet (wBox L γ) := fun L γ ↦
      MeasurableSet.iInter fun ab ↦ hstrip_meas ab (γ ab : ℕ)
    have hwGood_meas : ∀ L, MeasurableSet (wGood L) := fun L ↦
      MeasurableSet.iUnion fun γ ↦ hwBox_meas L γ
    have hwCell_meas : ∀ L o, MeasurableSet (wCell L o) := by
      intro L o; cases o with
      | some γ => exact hwBox_meas L γ
      | none => exact (hwGood_meas L).compl
    have hwCell_disj : ∀ L, Pairwise (Disjoint on wCell L) := by
      intro L o₁ o₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hw₁ hw₂
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact hne rfl
        | some γ₂ => exact hw₁ (Set.mem_iUnion.mpr ⟨γ₂, hw₂⟩)
      | some γ₁ =>
        cases o₂ with
        | none => exact hw₂ (Set.mem_iUnion.mpr ⟨γ₁, hw₁⟩)
        | some γ₂ =>
          have hex : ∃ ab : Idx, γ₁ ab ≠ γ₂ ab := by
            by_contra hall; push Not at hall; exact hne (congrArg some (funext hall))
          obtain ⟨ab, hab⟩ := hex
          have hval_ne : (γ₁ ab : ℕ) ≠ (γ₂ ab : ℕ) := Fin.val_ne_of_ne hab
          exact Set.disjoint_left.mp (hstrip_disj ab hval_ne)
            (Set.mem_iInter.mp hw₁ ab) (Set.mem_iInter.mp hw₂ ab)
    have hwCell_union : ∀ L, (⋃ o, wCell L o) = Set.univ := by
      intro L
      ext w
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hw : w ∈ wGood L
      · obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hw
        exact ⟨some γ, hγ⟩
      · exact ⟨none, hw⟩
    have hL_bound : ∀ L : ℕ,
        ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
            ENNReal.ofReal
              (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
              ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν ≤
          ENNReal.ofReal C_bound := by
      intro L
      let SubOpt := {o : Option (Idx → Fin (L + 1)) // (wCell L o).Nonempty}
      let eF : Fin (Fintype.card SubOpt) ≃ SubOpt := (Fintype.equivFin SubOpt).symm
      let F_fin : Fin (Fintype.card SubOpt) → Set W := fun l ↦ wCell L (eF l).1
      have hF_meas : ∀ l, MeasurableSet (F_fin l) := fun l ↦ hwCell_meas L (eF l).1
      have hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F_fin l₁) (F_fin l₂) := fun l₁ l₂ hne ↦
        hwCell_disj L (fun h ↦ hne (eF.injective (Subtype.ext h)))
      have hF_ne : ∀ l, (F_fin l).Nonempty := fun l ↦ (eF l).2
      have hF_univ : (⋃ l, F_fin l) = Set.univ := by
        rw [← hwCell_union L]
        ext w
        simp only [F_fin, Set.mem_iUnion]
        constructor
        · rintro ⟨l, hl⟩; exact ⟨(eF l).1, hl⟩
        · rintro ⟨o, ho⟩
          exact ⟨eF.symm ⟨o, ⟨w, ho⟩⟩, by simpa [eF] using ho⟩
      have hsum_real := hpart hF_meas hF_disj hF_ne hF_univ
      have hrew_cell : ∀ α β,
          (∑ l : Fin (Fintype.card SubOpt),
            ν.real (F_fin l) *
              (Real.logb 2 (cellInfDet p f (dyadicBox #p K n α)
                (dyadicBox #(pᶜ) K n β) (F_fin l)) - Real.logb 2 c')) =
          ∑ o : Option (Idx → Fin (L + 1)),
            if h : (wCell L o).Nonempty then
              ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o)
            else 0 := by
        intro α β
        have h1 :
            (∑ l : Fin (Fintype.card SubOpt),
              ν.real (F_fin l) *
                (Real.logb 2 (cellInfDet p f (dyadicBox #p K n α)
                  (dyadicBox #(pᶜ) K n β) (F_fin l)) - Real.logb 2 c')) =
            ∑ s : SubOpt,
              ν.real (wCell L ↑s) * sInf ((fun w ↦ φ (α, β) w) '' wCell L ↑s) := by
          rw [Fintype.sum_equiv eF _ (fun s : SubOpt ↦
            ν.real (wCell L ↑s) *
              (Real.logb 2 (cellInfDet p f (dyadicBox #p K n α)
                (dyadicBox #(pᶜ) K n β) (wCell L ↑s)) - Real.logb 2 c')) (fun _ ↦ rfl)]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [logb_cellInfDet_sub_eq_sInf_cellLowerEnv p f hc' hc'_det
            (dyadicBox_nonempty #p hK n α) (dyadicBox_nonempty #(pᶜ) hK n β) s.2]
        rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun o ↦ (wCell L o).Nonempty)
          (fun _ ↦ by simp)
          (fun o ↦ ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o)),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        split_ifs with h <;> rfl
      simp_rw [hrew_cell] at hsum_real
      have hinner_le : ∀ α β,
          ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν ≤
            ENNReal.ofReal (∑ o : Option (Idx → Fin (L + 1)),
              if h : (wCell L o).Nonempty then
                ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o)
              else 0) := by
        intro α β
        have hbox_le : ∀ γ : Idx → Fin (L + 1),
            ∫⁻ w in wBox L γ, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν ≤
              ENNReal.ofReal (if h : (wBox L γ).Nonempty then
                ν.real (wBox L γ) * sInf ((fun w ↦ φ (α, β) w) '' wBox L γ) else 0) := by
          intro γ
          split_ifs with hne
          · have hpt : ∀ w ∈ wBox L γ,
                ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ≤
                  ENNReal.ofReal (sInf ((fun w' ↦ φ (α, β) w') '' wBox L γ)) := by
              intro w hw
              refine ENNReal.ofReal_le_ofReal ?_
              have hw_ab := Set.mem_iInter.mp hw (α, β)
              have hinf_ge : ((γ (α, β) : ℕ) : ℝ) / (M : ℝ) ≤
                  sInf ((fun w' ↦ φ (α, β) w') '' wBox L γ) := by
                refine le_csInf (hne.image _) ?_
                rintro _ ⟨w', hw', rfl⟩
                exact (Set.mem_iInter.mp hw' (α, β)).1
              have hup : φ (α, β) w - (M : ℝ)⁻¹ ≤ ((γ (α, β) : ℕ) : ℝ) / (M : ℝ) := by
                have hlt := hw_ab.2
                push_cast at hlt
                have hdiv : (((γ (α, β) : ℕ) : ℝ) + 1) / (M : ℝ) =
                    ((γ (α, β) : ℕ) : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ := by
                  rw [add_div, one_div]
                linarith
              linarith
            have hinf_nonneg : 0 ≤ sInf ((fun w' ↦ φ (α, β) w') '' wBox L γ) :=
              le_csInf (hne.image _) (by rintro _ ⟨w', _, rfl⟩; exact hφ_nonneg _ w')
            calc
              ∫⁻ w in wBox L γ, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν
                  ≤ ∫⁻ _w in wBox L γ,
                      ENNReal.ofReal (sInf ((fun w' ↦ φ (α, β) w') '' wBox L γ)) ∂ν :=
                    setLIntegral_mono' (hwBox_meas L γ) hpt
              _ = ENNReal.ofReal (sInf ((fun w' ↦ φ (α, β) w') '' wBox L γ)) * ν (wBox L γ) := by
                    simp
              _ = ENNReal.ofReal (ν.real (wBox L γ) *
                    sInf ((fun w' ↦ φ (α, β) w') '' wBox L γ)) := by
                    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
                    rw [← ENNReal.ofReal_mul hinf_nonneg, mul_comm, measureReal_def]
          · have hemp : wBox L γ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            simp [hemp]
        have hgood_eq : ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν =
            ∑ γ : Idx → Fin (L + 1),
              ∫⁻ w in wBox L γ, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν := by
          dsimp only [wGood]
          rw [lintegral_iUnion (fun γ ↦ hwBox_meas L γ) (fun γ₁ γ₂ hne ↦
            hwCell_disj L (show (some γ₁ : Option (Idx → Fin (L + 1))) ≠ some γ₂ from
              fun h ↦ hne (Option.some.inj h))),
            tsum_fintype]
        have hterm_nonneg : ∀ o : Option (Idx → Fin (L + 1)),
            0 ≤ if h : (wCell L o).Nonempty then
              ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o) else 0 := by
          intro o
          split_ifs with hne
          · refine mul_nonneg measureReal_nonneg ?_
            exact le_csInf (hne.image _) (by rintro _ ⟨w', _, rfl⟩; exact hφ_nonneg _ w')
          · exact le_rfl
        rw [hgood_eq]
        calc
          ∑ γ : Idx → Fin (L + 1),
              ∫⁻ w in wBox L γ, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν
              ≤ ∑ γ : Idx → Fin (L + 1),
                  ENNReal.ofReal (if h : (wBox L γ).Nonempty then
                    ν.real (wBox L γ) * sInf ((fun w ↦ φ (α, β) w) '' wBox L γ) else 0) :=
                Finset.sum_le_sum fun γ _ ↦ hbox_le γ
          _ = ENNReal.ofReal (∑ γ : Idx → Fin (L + 1),
                if h : (wBox L γ).Nonempty then
                  ν.real (wBox L γ) * sInf ((fun w ↦ φ (α, β) w) '' wBox L γ) else 0) :=
                (ENNReal.ofReal_sum_of_nonneg fun γ _ ↦ hterm_nonneg (some γ)).symm
          _ ≤ ENNReal.ofReal (∑ o : Option (Idx → Fin (L + 1)),
                if h : (wCell L o).Nonempty then
                  ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o) else 0) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Fintype.sum_option]
                exact le_add_of_nonneg_left (hterm_nonneg none)
      have houter_nonneg : ∀ α β,
          0 ≤ Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β)) *
            ∑ o : Option (Idx → Fin (L + 1)),
              if h : (wCell L o).Nonempty then
                ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o) else 0 := by
        intro α β
        refine mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun o _ ↦ ?_)
        split_ifs with hne
        · exact mul_nonneg measureReal_nonneg
            (le_csInf (hne.image _) (by rintro _ ⟨w', _, rfl⟩; exact hφ_nonneg _ w'))
        · exact le_rfl
      calc
        ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
            ENNReal.ofReal
              (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
              ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν
            ≤ ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
                ENNReal.ofReal
                  (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β)) *
                    ∑ o : Option (Idx → Fin (L + 1)),
                      if h : (wCell L o).Nonempty then
                        ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o)
                      else 0) := by
              refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
              rw [ENNReal.ofReal_mul measureReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hinner_le α β) zero_le
        _ = ENNReal.ofReal
              (∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
                Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β)) *
                  ∑ o : Option (Idx → Fin (L + 1)),
                    if h : (wCell L o).Nonempty then
                      ν.real (wCell L o) * sInf ((fun w ↦ φ (α, β) w) '' wCell L o) else 0) := by
              conv_rhs =>
                rw [ENNReal.ofReal_sum_of_nonneg fun α _ ↦
                  Finset.sum_nonneg fun β _ ↦ houter_nonneg α β]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              conv_rhs =>
                rw [ENNReal.ofReal_sum_of_nonneg fun β _ ↦ houter_nonneg α β]
        _ ≤ ENNReal.ofReal C_bound := ENNReal.ofReal_le_ofReal hsum_real
    have hwGood_mono : Monotone wGood := by
      intro L₁ L₂ hL w hw
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hw
      refine Set.mem_iUnion.mpr
        ⟨fun ab ↦ ⟨(γ ab : ℕ), Nat.lt_of_lt_of_le (γ ab).2 (Nat.add_le_add_right hL 1)⟩, ?_⟩
      exact Set.mem_iInter.mpr fun ab ↦ Set.mem_iInter.mp hγ ab
    have hwGood_iUnion : (⋃ L : ℕ, wGood L) = Set.univ := by
      ext w
      simp only [wGood, wBox, Set.mem_iUnion, Set.mem_iInter, Set.mem_univ, iff_true]
      have hex : ∀ ab : Idx, ∃ m : ℕ, w ∈ strip ab m := by
        intro ab
        have hu := hstrip_union ab
        have hw_u : w ∈ ⋃ m : ℕ, strip ab m := by rw [hu]; trivial
        exact Set.mem_iUnion.mp hw_u
      choose m_of hm_of using hex
      let L := Finset.univ.sup m_of
      refine ⟨L, fun ab ↦ ⟨m_of ab, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ ab))⟩, ?_⟩
      exact hm_of
    have hsup_L : ∀ α β,
        ∫⁻ w, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν =
          ⨆ L : ℕ, ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν := by
      intro α β
      conv_rhs => arg 1; ext L; rw [← lintegral_indicator (hwGood_meas L)]
      rw [← lintegral_iSup
        (f := fun L w ↦ (wGood L).indicator (fun w' ↦ ENNReal.ofReal (φ (α, β) w' - (M : ℝ)⁻¹)) w)
        (fun L ↦ (ENNReal.measurable_ofReal.comp ((hφ_meas (α, β)).sub measurable_const)).indicator
          (hwGood_meas L))
        (fun L₁ L₂ hL w ↦
          Set.indicator_le_indicator_of_subset (hwGood_mono hL) (fun _ ↦ zero_le) w)]
      congr 1; ext w
      obtain ⟨L₀, hL₀⟩ := Set.mem_iUnion.mp (hwGood_iUnion ▸ Set.mem_univ w)
      refine le_antisymm (le_iSup_of_le L₀ (by simp [hL₀])) (iSup_le fun L ↦ ?_)
      by_cases hL : w ∈ wGood L <;> simp [hL]
    have hint_mono : ∀ α β, Monotone
        (fun L ↦ ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν) :=
      fun _ _ _ _ hL ↦ setLIntegral_mono' (hwGood_meas _) (fun _ _ ↦ le_rfl) |>.trans
        (lintegral_mono_set (hwGood_mono hL))
    simp_rw [hsup_L]
    have hstep_β :
        (∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
          ENNReal.ofReal
            (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
            ⨆ L : ℕ, ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν) ≤
        ∑ α : Fin #p → Fin (2 ^ n),
          ⨆ L : ℕ, ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
            ENNReal.ofReal
              (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
              ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν :=
      Finset.sum_le_sum fun α _ ↦ finset_sum_mul_iSup_le_iSup_sum Finset.univ _ _
        fun β _ ↦ hint_mono α β
    have hstep_α :
        (∑ α : Fin #p → Fin (2 ^ n),
          ⨆ L : ℕ, ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
            ENNReal.ofReal
              (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
              ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν) ≤
        ⨆ L : ℕ, ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
          ENNReal.ofReal
            (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
            ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν := by
      simpa only [one_mul] using finset_sum_mul_iSup_le_iSup_sum Finset.univ (fun _ ↦ (1 : ℝ≥0∞))
        (fun α L ↦ ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
          ENNReal.ofReal
            (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
            ∫⁻ w in wGood L, ENNReal.ofReal (φ (α, β) w - (M : ℝ)⁻¹) ∂ν)
        (fun α _ L₁ L₂ hL ↦ Finset.sum_le_sum fun β _ ↦
          mul_le_mul_of_nonneg_left (hint_mono α β hL) zero_le)
    exact (hstep_β.trans hstep_α).trans (iSup_le fun L ↦ hL_bound L)
  have hsup_M : ∀ α β,
      ∫⁻ w, ENNReal.ofReal (φ (α, β) w) ∂ν =
        ⨆ M : ℕ, ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν := by
    intro α β
    rw [← lintegral_iSup
      (f := fun M w ↦ ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹))
      (fun M ↦ ENNReal.measurable_ofReal.comp ((hφ_meas (α, β)).sub measurable_const))
      (fun M₁ M₂ hM w ↦ ENNReal.ofReal_le_ofReal (by
        have hle : (((M₂ + 1 : ℕ) : ℝ))⁻¹ ≤ (((M₁ + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hM 1)
        linarith))]
    congr 1
    ext w
    have hlim : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (ENNReal.ofReal (φ (α, β) w))) := by
      refine (ENNReal.continuous_ofReal.tendsto (φ (α, β) w)).comp ?_
      have hinv : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h0 : 𝓝 (φ (α, β) w - 0) = 𝓝 (φ (α, β) w) := by rw [sub_zero]
      rw [← h0]
      exact (tendsto_const_nhds (x := φ (α, β) w)).sub hinv
    have hmono_pt : Monotone (fun M : ℕ ↦ ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹)) :=
      fun M₁ M₂ hM ↦ ENNReal.ofReal_le_ofReal (by
        have hle : (((M₂ + 1 : ℕ) : ℝ))⁻¹ ≤ (((M₁ + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hM 1)
        linarith)
    exact tendsto_nhds_unique hlim (tendsto_atTop_iSup hmono_pt)
  have hint_M_mono : ∀ α β, Monotone
      (fun M : ℕ ↦ ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν) :=
    fun α β M₁ M₂ hM ↦ lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (by
      have hle : (((M₂ + 1 : ℕ) : ℝ))⁻¹ ≤ (((M₁ + 1 : ℕ) : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hM 1)
      linarith)
  change
    (∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
      ENNReal.ofReal
        (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
        ∫⁻ w, ENNReal.ofReal (φ (α, β) w) ∂ν) ≤ ENNReal.ofReal C_bound
  simp_rw [hsup_M]
  have hstep_Mβ :
      (∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
        ENNReal.ofReal
          (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
          ⨆ M : ℕ, ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν) ≤
      ∑ α : Fin #p → Fin (2 ^ n),
        ⨆ M : ℕ, ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
          ENNReal.ofReal
            (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
            ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν :=
    Finset.sum_le_sum fun α _ ↦ finset_sum_mul_iSup_le_iSup_sum Finset.univ _ _
      fun β _ ↦ hint_M_mono α β
  have hstep_Mα :
      (∑ α : Fin #p → Fin (2 ^ n),
        ⨆ M : ℕ, ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
          ENNReal.ofReal
            (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
            ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν) ≤
      ⨆ M : ℕ, ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
        ENNReal.ofReal
          (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
          ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν := by
    simpa only [one_mul] using finset_sum_mul_iSup_le_iSup_sum Finset.univ (fun _ ↦ (1 : ℝ≥0∞))
      (fun α M ↦ ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
        ENNReal.ofReal
          (Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K n α ×ˢ dyadicBox #(pᶜ) K n β))) *
          ∫⁻ w, ENNReal.ofReal (φ (α, β) w - ((M + 1 : ℕ) : ℝ)⁻¹) ∂ν)
      (fun α _ M₁ M₂ hM ↦ Finset.sum_le_sum fun β _ ↦
        mul_le_mul_of_nonneg_left (hint_M_mono α β hM) zero_le)
  exact (hstep_Mβ.trans hstep_Mα).trans (iSup_le fun M ↦ hM_bound (M + 1) (Nat.le_add_left 1 M))

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [lintegral_add_left (hf x (Finset.mem_insert_self x s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Monotone-convergence lower Lebesgue integral bound**: for `p` satisfying uniform partial
Jacobian positivity and complement decoupling, the lower Lebesgue integral of the shifted
nonnegative logarithmic partial Jacobian determinant is bounded above by
`ENNReal.ofReal (channelCapacity 𝓜 - Real.logb 2 (min c (1 / 2)))`. -/
theorem lintegral_logb_partialJacobianDet_sub_le
    {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (p : Finset (Fin N))
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W),
      c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hcond : HasCondBoundedDensity p x₀ P) :
    let c' := min c (1 / 2)
    ∫⁻ zw : (Fin N → ℝ) × W,
      ENNReal.ofReal
        (Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1| - Real.logb 2 c')
      ∂((coordMarginal Q).prod ν) ≤
        ENNReal.ofReal (channelCapacity 𝓜 - Real.logb 2 c') := by
  classical
  intro c'
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hQ_prob : IsProbabilityMeasure Q :=
    ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← hν 0, Measure.map_apply (hw 0) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  let Q₀ := coordMarginal Q
  have hc'_pos : 0 < c' := lt_min hc0 (by norm_num)
  have hc'_lt_one : c' < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  have hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z| :=
    fun z w ↦ (min_le_left c (1 / 2)).trans_lt (hc_det z w)
  have hlogc'_neg : Real.logb 2 c' < 0 :=
    Real.logb_neg hb2 hc'_pos hc'_lt_one
  have hnonempty_M : Nonempty 𝓜 := γ.nonempty_alphabet
  have hcap_nonneg : 0 ≤ channelCapacity 𝓜 := channelCapacity_nonneg_of_nonempty
  have hC_nonneg : 0 ≤ channelCapacity 𝓜 - Real.logb 2 c' := by linarith
  let h_pos : (Fin N → ℝ) × W → ℝ := fun zw ↦
    Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1| - Real.logb 2 c'
  have hh_nonneg : ∀ zw, 0 ≤ h_pos zw := fun zw ↦ by
    have hle := Real.logb_le_logb_of_le hb2 hc'_pos (hc'_det zw.1 zw.2).le
    linarith
  have hh_meas : Measurable h_pos := by
    have hdet_meas : Measurable (fun zw : (Fin N → ℝ) × W ↦
        |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|) :=
      continuous_abs.measurable.comp (measurable_partialJacobianDet p hf hC1)
    have heq : h_pos = fun zw ↦
        Real.log |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1| / Real.log 2 -
          Real.logb 2 c' := rfl
    rw [heq]
    exact ((Real.measurable_log.comp hdet_meas).div_const _).sub measurable_const
  let cube : ℕ → Set (Fin N → ℝ) := fun K ↦
    Set.univ.pi (fun _ : Fin N ↦ Set.Icc (-((K + 1 : ℕ) : ℝ)) ((K + 1 : ℕ) : ℝ))
  have hcube_meas : ∀ K, MeasurableSet (cube K) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcube_mono : Monotone cube := by
    intro K₁ K₂ hK z hz r _
    have hK' : ((K₁ + 1 : ℕ) : ℝ) ≤ ((K₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hK 1
    exact ⟨by linarith [(hz r trivial).1], by linarith [(hz r trivial).2]⟩
  have hcube_iUnion : (⋃ K : ℕ, cube K) = Set.univ := by
    ext z
    simp only [cube, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      iff_true]
    let K := Finset.univ.sup fun i : Fin N ↦ ⌈|z i|⌉₊
    refine ⟨K, fun i ↦ ?_⟩
    have hle : |z i| ≤ ((K + 1 : ℕ) : ℝ) := by
      have h1 : |z i| ≤ (⌈|z i|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈|z i|⌉₊ : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun j : Fin N ↦ ⌈|z j|⌉₊) (Finset.mem_univ i)
      push_cast; linarith
    exact abs_le.mp hle
  have hcube_K_bound : ∀ K : ℕ,
      ∫⁻ zw in cube K ×ˢ Set.univ, ENNReal.ofReal (h_pos zw) ∂(Q₀.prod ν) ≤
        ENNReal.ofReal (channelCapacity 𝓜 - Real.logb 2 c') := by
    intro K
    let K' := K + 1
    have hK'_pos : 1 ≤ K' := Nat.le_add_left 1 K
    let Φ_env : ℕ → (Fin N → ℝ) × W → ℝ≥0∞ := fun n zw ↦
      ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
        ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
          (fun _ ↦ ENNReal.ofReal
            (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) zw.2)) zw.1
    have hΦ_meas : ∀ n, Measurable (Φ_env n) := by
      intro n
      refine Finset.measurable_sum Finset.univ fun α _ ↦
        Finset.measurable_sum Finset.univ fun β _ ↦ ?_
      have hset_meas : MeasurableSet
          ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)) :=
        ((measurableSet_dyadicBox #p K' n α).prod (measurableSet_dyadicBox #(pᶜ) K' n β)).preimage
          (coordSplitEquiv p).continuous.measurable
      have hval_meas : Measurable (fun zw : (Fin N → ℝ) × W ↦ ENNReal.ofReal
          (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) zw.2)) :=
        (ENNReal.measurable_ofReal.comp (measurable_cellLowerEnv p hf hC1 hc'_pos hc'_det
          (dyadicBox_nonempty #p hK'_pos n α) (dyadicBox_nonempty #(pᶜ) hK'_pos n β))).comp
          measurable_snd
      exact hval_meas.indicator (hset_meas.preimage measurable_fst)
    have hΦ_mono : Monotone Φ_env := by
      intro n₁ n₂ hn
      induction hn with
      | refl => exact le_rfl
      | @step m _ ih =>
        refine ih.trans fun zw ↦ ?_
        dsimp only [Φ_env]
        by_cases hmem : coordSplitEquiv p zw.1 ∈
            (⋃ α : Fin #p → Fin (2 ^ (m + 1)), dyadicBox #p K' (m + 1) α) ×ˢ
              (⋃ β : Fin #(pᶜ) → Fin (2 ^ (m + 1)), dyadicBox #(pᶜ) K' (m + 1) β)
        · obtain ⟨α₀, hα₀⟩ : ∃ α, (coordSplitEquiv p zw.1).1 ∈ dyadicBox #p K' (m + 1) α :=
            Set.mem_iUnion.mp hmem.1
          obtain ⟨β₀, hβ₀⟩ : ∃ β, (coordSplitEquiv p zw.1).2 ∈ dyadicBox #(pᶜ) K' (m + 1) β :=
            Set.mem_iUnion.mp hmem.2
          let α₁ : Fin #p → Fin (2 ^ m) := fun r ↦
            ⟨(α₀ r : ℕ) / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact (α₀ r).2)⟩
          let β₁ : Fin #(pᶜ) → Fin (2 ^ m) := fun r ↦
            ⟨(β₀ r : ℕ) / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact (β₀ r).2)⟩
          have hmem₀ : zw.1 ∈ (coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' (m + 1) α₀ ×ˢ dyadicBox #(pᶜ) K' (m + 1) β₀) :=
            Set.mem_preimage.mpr ⟨hα₀, hβ₀⟩
          have hmem₁ : zw.1 ∈ (coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' m α₁ ×ˢ dyadicBox #(pᶜ) K' m β₁) :=
            Set.mem_preimage.mpr ⟨dyadicBox_subset_div_two #p K' m α₀ hα₀,
              dyadicBox_subset_div_two #(pᶜ) K' m β₀ hβ₀⟩
          have hsum_m :
              (∑ α : Fin #p → Fin (2 ^ m), ∑ β : Fin #(pᶜ) → Fin (2 ^ m),
                ((coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' m α ×ˢ dyadicBox #(pᶜ) K' m β)).indicator
                  (fun _ ↦ ENNReal.ofReal (cellLowerEnv p f c'
                    (dyadicBox #p K' m α) (dyadicBox #(pᶜ) K' m β) zw.2)) zw.1) =
              ENNReal.ofReal
                (cellLowerEnv p f c' (dyadicBox #p K' m α₁) (dyadicBox #(pᶜ) K' m β₁) zw.2) := by
            rw [Finset.sum_eq_single α₁, Finset.sum_eq_single β₁]
            · simp [hmem₁]
            · intro β _ hne
              have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' m α₁ ×ˢ dyadicBox #(pᶜ) K' m β) := by
                intro h
                exact Set.disjoint_left.mp (pairwise_disjoint_dyadicBox #(pᶜ) K' m hne) h.2 hmem₁.2
              simp [hnot]
            · intro habs; exact absurd (Finset.mem_univ β₁) habs
            · intro α _ hne
              refine Finset.sum_eq_zero fun β _ ↦ ?_
              have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' m α ×ˢ dyadicBox #(pᶜ) K' m β) := by
                intro h
                exact Set.disjoint_left.mp (pairwise_disjoint_dyadicBox #p K' m hne) h.1 hmem₁.1
              simp [hnot]
            · intro habs; exact absurd (Finset.mem_univ α₁) habs
          have hsum_m1 :
              (∑ α : Fin #p → Fin (2 ^ (m + 1)), ∑ β : Fin #(pᶜ) → Fin (2 ^ (m + 1)),
                ((coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' (m + 1) α ×ˢ dyadicBox #(pᶜ) K' (m + 1) β)).indicator
                  (fun _ ↦ ENNReal.ofReal (cellLowerEnv p f c'
                    (dyadicBox #p K' (m + 1) α) (dyadicBox #(pᶜ) K' (m + 1) β) zw.2)) zw.1) =
              ENNReal.ofReal (cellLowerEnv p f c'
                (dyadicBox #p K' (m + 1) α₀) (dyadicBox #(pᶜ) K' (m + 1) β₀) zw.2) := by
            rw [Finset.sum_eq_single α₀, Finset.sum_eq_single β₀]
            · simp [hmem₀]
            · intro β _ hne
              have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' (m + 1) α₀ ×ˢ dyadicBox #(pᶜ) K' (m + 1) β) := by
                intro h
                exact Set.disjoint_left.mp
                  (pairwise_disjoint_dyadicBox #(pᶜ) K' (m + 1) hne) h.2 hmem₀.2
              simp [hnot]
            · intro habs; exact absurd (Finset.mem_univ β₀) habs
            · intro α _ hne
              refine Finset.sum_eq_zero fun β _ ↦ ?_
              have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' (m + 1) α ×ˢ dyadicBox #(pᶜ) K' (m + 1) β) := by
                intro h
                exact Set.disjoint_left.mp
                  (pairwise_disjoint_dyadicBox #p K' (m + 1) hne) h.1 hmem₀.1
              simp [hnot]
            · intro habs; exact absurd (Finset.mem_univ α₀) habs
          rw [hsum_m, hsum_m1]
          refine ENNReal.ofReal_le_ofReal ?_
          refine le_csInf
            (((dyadicBox_nonempty #p hK'_pos (m + 1) α₀).prod
              (dyadicBox_nonempty #(pᶜ) hK'_pos (m + 1) β₀)).image _) ?_
          rintro _ ⟨xy, hxy, rfl⟩
          exact cellLowerEnv_le hc'_pos hc'_det
            (dyadicBox_subset_div_two #p K' m α₀ hxy.1)
            (dyadicBox_subset_div_two #(pᶜ) K' m β₀ hxy.2) zw.2
        · have hnot_m : coordSplitEquiv p zw.1 ∉
              (⋃ α : Fin #p → Fin (2 ^ m), dyadicBox #p K' m α) ×ˢ
                (⋃ β : Fin #(pᶜ) → Fin (2 ^ m), dyadicBox #(pᶜ) K' m β) := by
            rwa [iUnion_dyadicBox #p K' m, iUnion_dyadicBox #(pᶜ) K' m,
              ← iUnion_dyadicBox #p K' (m + 1), ← iUnion_dyadicBox #(pᶜ) K' (m + 1)]
          have hzero_m :
              (∑ α : Fin #p → Fin (2 ^ m), ∑ β : Fin #(pᶜ) → Fin (2 ^ m),
                ((coordSplitEquiv p) ⁻¹'
                  (dyadicBox #p K' m α ×ˢ dyadicBox #(pᶜ) K' m β)).indicator
                  (fun _ ↦ ENNReal.ofReal (cellLowerEnv p f c'
                    (dyadicBox #p K' m α) (dyadicBox #(pᶜ) K' m β) zw.2)) zw.1) = 0 := by
            refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
            have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                (dyadicBox #p K' m α ×ˢ dyadicBox #(pᶜ) K' m β) := by
              intro h
              exact hnot_m ⟨Set.mem_iUnion.mpr ⟨α, h.1⟩, Set.mem_iUnion.mpr ⟨β, h.2⟩⟩
            simp [hnot]
          rw [hzero_m]
          exact zero_le
    have hΦ_sup : (⨆ n : ℕ, Φ_env n) =
        (cube K ×ˢ Set.univ).indicator (fun zw ↦ ENNReal.ofReal (h_pos zw)) := by
      ext zw
      rw [iSup_apply]
      by_cases hzw : zw ∈ cube K ×ˢ Set.univ
      · rw [Set.indicator_of_mem hzw]
        have hzK : zw.1 ∈ cube K := hzw.1
        have hbox_mem : ∀ n, coordSplitEquiv p zw.1 ∈
            (⋃ α : Fin #p → Fin (2 ^ n), dyadicBox #p K' n α) ×ˢ
              (⋃ β : Fin #(pᶜ) → Fin (2 ^ n), dyadicBox #(pᶜ) K' n β) := by
          intro n
          rw [iUnion_dyadicBox #p K' n, iUnion_dyadicBox #(pᶜ) K' n]
          refine ⟨fun r _ ↦ ?_, fun r _ ↦ ?_⟩
          · exact hzK (p.orderEmbOfFin rfl r) trivial
          · exact hzK (pᶜ.orderEmbOfFin rfl r) trivial
        have hΦ_eval : ∀ n, ∃ α β,
            coordProj p zw.1 ∈ dyadicBox #p K' n α ∧
            coordProj pᶜ zw.1 ∈ dyadicBox #(pᶜ) K' n β ∧
            Φ_env n zw = ENNReal.ofReal
              (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) zw.2) := by
          intro n
          obtain ⟨α₀, hα₀⟩ : ∃ α, coordProj p zw.1 ∈ dyadicBox #p K' n α :=
            Set.mem_iUnion.mp (hbox_mem n).1
          obtain ⟨β₀, hβ₀⟩ : ∃ β, coordProj pᶜ zw.1 ∈ dyadicBox #(pᶜ) K' n β :=
            Set.mem_iUnion.mp (hbox_mem n).2
          refine ⟨α₀, β₀, hα₀, hβ₀, ?_⟩
          have hmem₀ : zw.1 ∈ (coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α₀ ×ˢ dyadicBox #(pᶜ) K' n β₀) :=
            Set.mem_preimage.mpr ⟨hα₀, hβ₀⟩
          dsimp only [Φ_env]
          rw [Finset.sum_eq_single α₀, Finset.sum_eq_single β₀]
          · simp [hmem₀]
          · intro β _ hne
            have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                (dyadicBox #p K' n α₀ ×ˢ dyadicBox #(pᶜ) K' n β) := by
              intro h
              exact Set.disjoint_left.mp (pairwise_disjoint_dyadicBox #(pᶜ) K' n hne) h.2 hmem₀.2
            simp [hnot]
          · intro habs; exact absurd (Finset.mem_univ β₀) habs
          · intro α _ hne
            refine Finset.sum_eq_zero fun β _ ↦ ?_
            have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
                (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β) := by
              intro h
              exact Set.disjoint_left.mp (pairwise_disjoint_dyadicBox #p K' n hne) h.1 hmem₀.1
            simp [hnot]
          · intro habs; exact absurd (Finset.mem_univ α₀) habs
        have hle_sup : (⨆ n, Φ_env n zw) ≤ ENNReal.ofReal (h_pos zw) := by
          refine iSup_le fun n ↦ ?_
          obtain ⟨α₀, β₀, hα₀, hβ₀, hev⟩ := hΦ_eval n
          rw [hev]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle := cellLowerEnv_le hc'_pos hc'_det hα₀ hβ₀ zw.2
          have hsymm : (coordSplitEquiv p).symm (coordProj p zw.1, coordProj pᶜ zw.1) = zw.1 :=
            (coordSplitEquiv p).symm_apply_apply zw.1
          simpa [h_pos, hsymm] using hle
        refine le_antisymm hle_sup ?_
        have hcont_xy : ContinuousAt
            (fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
              h_pos ((coordSplitEquiv p).symm xy, zw.2))
            (coordSplitEquiv p zw.1) := by
          have hdet_cont : Continuous (fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
              |partialJacobianDet p (fun z' ↦ f (z', zw.2)) ((coordSplitEquiv p).symm xy)|) :=
            continuous_abs.comp ((continuous_partialJacobianDet p (hC1 zw.2)).comp
              (coordSplitEquiv p).symm.continuous)
          have hpos_det : |partialJacobianDet p (fun z' ↦ f (z', zw.2))
              ((coordSplitEquiv p).symm (coordSplitEquiv p zw.1))| ≠ 0 :=
            (hc'_pos.trans (hc'_det _ zw.2)).ne'
          have hlog_at : ContinuousAt
              (fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
                Real.log |partialJacobianDet p (fun z' ↦ f (z', zw.2))
                  ((coordSplitEquiv p).symm xy)|)
              (coordSplitEquiv p zw.1) :=
            (Real.continuousAt_log hpos_det).comp_of_eq hdet_cont.continuousAt rfl
          have heq_fn : (fun xy : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) ↦
              h_pos ((coordSplitEquiv p).symm xy, zw.2)) = fun xy ↦
              Real.log |partialJacobianDet p (fun z' ↦ f (z', zw.2))
                ((coordSplitEquiv p).symm xy)| / Real.log 2 - Real.logb 2 c' := rfl
          rw [heq_fn]
          exact (hlog_at.div_const _).sub continuousAt_const
        have hlim_env : Tendsto (fun n ↦ Φ_env n zw) atTop (𝓝 (ENNReal.ofReal (h_pos zw))) := by
          have hlim_real : Tendsto (fun n ↦ (Φ_env n zw).toReal) atTop (𝓝 (h_pos zw)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_xy (ε / 2) (half_pos hε)
            have hsymm_eq :
                h_pos ((coordSplitEquiv p).symm (coordSplitEquiv p zw.1), zw.2) = h_pos zw := by
              rw [(coordSplitEquiv p).symm_apply_apply]
            have hmesh_lim : Tendsto (fun n : ℕ ↦ 2 * (K' : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
              have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb2)
              simpa [div_eq_mul_inv] using hpow.const_mul (2 * (K' : ℝ))
            obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hmesh_lim).2 δ hδ_pos)
            refine ⟨N₀, fun n hn ↦ ?_⟩
            obtain ⟨α₀, β₀, hα₀, hβ₀, hev⟩ := hΦ_eval n
            have hbox_le_h :
                cellLowerEnv p f c' (dyadicBox #p K' n α₀) (dyadicBox #(pᶜ) K' n β₀) zw.2 ≤
                  h_pos zw := by
              have hle := cellLowerEnv_le hc'_pos hc'_det hα₀ hβ₀ zw.2
              have hsymm : (coordSplitEquiv p).symm (coordProj p zw.1, coordProj pᶜ zw.1) = zw.1 :=
                (coordSplitEquiv p).symm_apply_apply zw.1
              simpa [h_pos, hsymm] using hle
            have hbox_ge_h : h_pos zw - ε <
                cellLowerEnv p f c' (dyadicBox #p K' n α₀) (dyadicBox #(pᶜ) K' n β₀) zw.2 := by
              have hlt_inf : h_pos zw - ε / 2 ≤
                  cellLowerEnv p f c' (dyadicBox #p K' n α₀) (dyadicBox #(pᶜ) K' n β₀) zw.2 := by
                refine le_csInf
                  (((dyadicBox_nonempty #p hK'_pos n α₀).prod
                    (dyadicBox_nonempty #(pᶜ) hK'_pos n β₀)).image _) ?_
                rintro _ ⟨xy, hxy, rfl⟩
                have hdist : dist xy (coordSplitEquiv p zw.1) < δ := by
                  rw [Prod.dist_eq]
                  refine max_lt ?_ ?_
                  · exact (dyadicBox_dist_le #p K' n α₀ hxy.1 hα₀).trans_lt (hN₀ n hn)
                  · exact (dyadicBox_dist_le #(pᶜ) K' n β₀ hxy.2 hβ₀).trans_lt (hN₀ n hn)
                have hd_xy := hδ hdist
                rw [hsymm_eq, Real.dist_eq, abs_sub_lt_iff] at hd_xy
                dsimp only [h_pos] at hd_xy ⊢
                linarith
              have hhalf : ε / 2 < ε := half_lt_self hε
              linarith
            have hreal_val : (Φ_env n zw).toReal =
                cellLowerEnv p f c' (dyadicBox #p K' n α₀) (dyadicBox #(pᶜ) K' n β₀) zw.2 := by
              rw [hev, ENNReal.toReal_ofReal
                (cellLowerEnv_nonneg hc'_pos hc'_det (dyadicBox_nonempty #p hK'_pos n α₀)
                  (dyadicBox_nonempty #(pᶜ) hK'_pos n β₀) zw.2)]
            rw [Real.dist_eq, hreal_val, abs_sub_lt_iff]
            exact ⟨by linarith, by linarith⟩
          have hfin_env : ∀ n, Φ_env n zw ≠ ⊤ := by
            intro n
            obtain ⟨α₀, β₀, _, _, hev⟩ := hΦ_eval n
            rw [hev]
            exact ENNReal.ofReal_ne_top
          have heq_f : (fun n ↦ Φ_env n zw) = fun n ↦ ENNReal.ofReal (Φ_env n zw).toReal :=
            funext fun n ↦ (ENNReal.ofReal_toReal (hfin_env n)).symm
          rw [heq_f]
          exact (ENNReal.continuous_ofReal.tendsto (h_pos zw)).comp hlim_real
        exact (tendsto_nhds_unique (tendsto_atTop_iSup fun n₁ n₂ hn ↦ hΦ_mono hn zw) hlim_env).ge
      · rw [Set.indicator_of_notMem hzw]
        have hz_notK : zw.1 ∉ cube K := fun hzK ↦ hzw ⟨hzK, trivial⟩
        have hzero : ∀ n, Φ_env n zw = 0 := by
          intro n
          dsimp only [Φ_env]
          refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
          have hnot : zw.1 ∉ (coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β) := by
            intro h
            apply hz_notK
            intro i _
            by_cases hip : i ∈ p
            · let r := (p.orderIsoOfFin rfl).symm ⟨i, hip⟩
              have hr_eq : p.orderEmbOfFin rfl r = i :=
                congrArg Subtype.val ((p.orderIsoOfFin rfl).apply_symm_apply ⟨i, hip⟩)
              rw [← hr_eq]
              have hr_u : coordProj p zw.1 r ∈ ⋃ i', dyadicIcc K' n i' :=
                Set.mem_iUnion.mpr ⟨α r, h.1 r trivial⟩
              rwa [iUnion_dyadicIcc K' n] at hr_u
            · let r := (pᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hip⟩
              have hr_eq : pᶜ.orderEmbOfFin rfl r = i := congrArg Subtype.val
                ((pᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨i, Finset.mem_compl.mpr hip⟩)
              rw [← hr_eq]
              have hr_u : coordProj pᶜ zw.1 r ∈ ⋃ i', dyadicIcc K' n i' :=
                Set.mem_iUnion.mpr ⟨β r, h.2 r trivial⟩
              rwa [iUnion_dyadicIcc K' n] at hr_u
          simp [hnot]
        simp [hzero]
    have hΦ_int_bound : ∀ n : ℕ,
        ∫⁻ zw, Φ_env n zw ∂(Q₀.prod ν) ≤ ENNReal.ofReal (channelCapacity 𝓜 - Real.logb 2 c') := by
      intro n
      have hset_meas : ∀ α β, MeasurableSet
          ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)) := fun α β ↦
        ((measurableSet_dyadicBox #p K' n α).prod
          (measurableSet_dyadicBox #(pᶜ) K' n β)).preimage
          (coordSplitEquiv p).continuous.measurable
      have hterm_meas : ∀ α β, Measurable (fun zw : (Fin N → ℝ) × W ↦
          ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
            (fun _ ↦ ENNReal.ofReal
              (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) zw.2)) zw.1) :=
        fun α β ↦ ((ENNReal.measurable_ofReal.comp (measurable_cellLowerEnv p hf hC1 hc'_pos hc'_det
          (dyadicBox_nonempty #p hK'_pos n α)
          (dyadicBox_nonempty #(pᶜ) hK'_pos n β))).comp measurable_snd).indicator
          ((hset_meas α β).preimage measurable_fst)
      have hprod_eval :
          ∫⁻ zw, Φ_env n zw ∂(Q₀.prod ν) =
            ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
              ENNReal.ofReal (Q₀.real ((coordSplitEquiv p) ⁻¹'
                (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β))) *
                ∫⁻ w, ENNReal.ofReal
                  (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w) ∂ν := by
        rw [MeasureTheory.lintegral_prod _ (hΦ_meas n).aemeasurable]
        dsimp only [Φ_env]
        have hinner_sum : ∀ z : Fin N → ℝ,
            (∫⁻ w, ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
              ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
                (fun _ ↦ ENNReal.ofReal
                  (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z ∂ν) =
            ∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
              ∫⁻ w, ((coordSplitEquiv p) ⁻¹'
                (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
                (fun _ ↦ ENNReal.ofReal
                  (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z ∂ν := by
          intro z
          rw [lintegral_finset_sum_meas ν Finset.univ
            (fun α w ↦ ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
              ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
                (fun _ ↦ ENNReal.ofReal
                  (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z)
            (fun α _ ↦ Finset.measurable_sum Finset.univ fun β _ ↦
              (hterm_meas α β).comp (measurable_const.prodMk measurable_id))]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [lintegral_finset_sum_meas ν Finset.univ
            (fun β w ↦
              ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
                (fun _ ↦ ENNReal.ofReal
                  (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z)
            (fun β _ ↦ (hterm_meas α β).comp (measurable_const.prodMk measurable_id))]
        simp_rw [hinner_sum]
        rw [lintegral_finset_sum_meas Q₀ Finset.univ
          (fun α z ↦ ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
            ∫⁻ w, ((coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
              (fun _ ↦ ENNReal.ofReal
                (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z ∂ν)
          (fun α _ ↦ Finset.measurable_sum Finset.univ fun β _ ↦
            (hterm_meas α β).lintegral_prod_right')]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [lintegral_finset_sum_meas Q₀ Finset.univ
          (fun β z ↦
            ∫⁻ w, ((coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
              (fun _ ↦ ENNReal.ofReal
                (cellLowerEnv p f c' (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z ∂ν)
          (fun β _ ↦ (hterm_meas α β).lintegral_prod_right')]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hsplit_fn : ∀ z,
            (∫⁻ w, ((coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
              (fun _ ↦ ENNReal.ofReal (cellLowerEnv p f c'
                (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w)) z ∂ν) =
            ((coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)).indicator
              (fun _ ↦ ∫⁻ w, ENNReal.ofReal (cellLowerEnv p f c'
                (dyadicBox #p K' n α) (dyadicBox #(pᶜ) K' n β) w) ∂ν) z := by
          intro z
          by_cases hz : z ∈ (coordSplitEquiv p) ⁻¹'
              (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β) <;> simp [hz]
        simp_rw [hsplit_fn]
        rw [lintegral_indicator (hset_meas α β), setLIntegral_const, mul_comm, measureReal_def]
        conv_lhs => lhs; rw [← ENNReal.ofReal_toReal (measure_ne_top Q₀ _)]
      rw [hprod_eval]
      refine lintegral_cellLowerEnv_le_of_finite_partition p hf hC1 hc'_pos hc'_det
        hK'_pos n ?_
      intro f_card F hF_meas hF_disj hF_ne hF_univ
      let eD := (Fintype.equivFin (Fin #p → Fin (2 ^ n))).symm
      let eE := (Fintype.equivFin (Fin #(pᶜ) → Fin (2 ^ n))).symm
      let D_fin : Fin (Fintype.card (Fin #p → Fin (2 ^ n))) → Set (Fin #p → ℝ) :=
        fun j ↦ dyadicBox #p K' n (eD j)
      let E_fin : Fin (Fintype.card (Fin #(pᶜ) → Fin (2 ^ n))) → Set (Fin #(pᶜ) → ℝ) :=
        fun k ↦ dyadicBox #(pᶜ) K' n (eE k)
      have hD_fin_meas : ∀ j, MeasurableSet (D_fin j) :=
        fun j ↦ measurableSet_dyadicBox #p K' n (eD j)
      have hE_fin_meas : ∀ k, MeasurableSet (E_fin k) :=
        fun k ↦ measurableSet_dyadicBox #(pᶜ) K' n (eE k)
      have hD_fin_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D_fin j₁) (D_fin j₂) := fun j₁ j₂ hne ↦
        pairwise_disjoint_dyadicBox #p K' n (fun h ↦ hne (eD.injective h))
      have hE_fin_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E_fin k₁) (E_fin k₂) := fun k₁ k₂ hne ↦
        pairwise_disjoint_dyadicBox #(pᶜ) K' n (fun h ↦ hne (eE.injective h))
      have hD_fin_ne : ∀ j, (D_fin j).Nonempty := fun j ↦ dyadicBox_nonempty #p hK'_pos n (eD j)
      have hE_fin_ne : ∀ k, (E_fin k).Nonempty := fun k ↦ dyadicBox_nonempty #(pᶜ) hK'_pos n (eE k)
      have hD_fin_vol : volume (⋃ j, D_fin j) < ⊤ := by
        have hunion_eq : (⋃ j, D_fin j) =
            Set.univ.pi (fun _ : Fin #p ↦ Set.Icc (-(K' : ℝ)) (K' : ℝ)) := by
          rw [← iUnion_dyadicBox #p K' n]
          ext x
          simp only [D_fin, Set.mem_iUnion]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨eD j, hj⟩, fun ⟨α, hα⟩ ↦ ⟨eD.symm α, by simpa [eD] using hα⟩⟩
        rw [hunion_eq]
        change Measure.pi (fun _ : Fin #p ↦ (volume : Measure ℝ)) _ < ⊤
        rw [Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]
      have hfin := finite_partition_capacity_bound B γ p hf hx₀ hw hind_w hν hind_x₀
        hC1 hinj hunc hc0 hc_det hAMS hcond hD_fin_meas hE_fin_meas hF_meas
        hD_fin_disj hE_fin_disj hF_disj hD_fin_ne hE_fin_ne hF_ne hD_fin_vol hF_univ
      have hF_sum : ∑ l : Fin f_card, ν.real (F l) = 1 := by
        have h1 : ν (⋃ l, F l) = ∑ l : Fin f_card, ν (F l) := by
          rw [measure_iUnion hF_disj hF_meas, tsum_fintype]
        simp only [measureReal_def]
        rw [← ENNReal.toReal_sum fun l _ ↦ measure_ne_top ν (F l), ← h1, hF_univ,
          measure_univ, ENNReal.toReal_one]
      have htotal_prob :
          (∑ j, ∑ k, ∑ l,
            Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) * ν.real (F l)) +
          (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D_fin j) ×ˢ (⋃ k, E_fin k)))) = 1 := by
        have hinner_F : ∀ j k,
            (∑ l : Fin f_card,
              Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) * ν.real (F l)) =
            Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) := by
          intro j k
          rw [← Finset.mul_sum, hF_sum, mul_one]
        simp_rw [hinner_F]
        let G_jk : Fin _ × Fin _ → Set (Fin N → ℝ) := fun jk ↦
          (coordSplitEquiv p) ⁻¹' (D_fin jk.1 ×ˢ E_fin jk.2)
        have hG_meas : ∀ jk, MeasurableSet (G_jk jk) := fun jk ↦
          ((hD_fin_meas jk.1).prod (hE_fin_meas jk.2)).preimage
            (coordSplitEquiv p).continuous.measurable
        have hG_disj : Pairwise (Disjoint on G_jk) := by
          intro jk₁ jk₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro z hz₁ hz₂
          by_cases hj : jk₁.1 = jk₂.1
          · exact Set.disjoint_left.mp (hE_fin_disj fun hk ↦ hne (Prod.ext hj hk)) hz₁.2 hz₂.2
          · exact Set.disjoint_left.mp (hD_fin_disj hj) hz₁.1 hz₂.1
        have hG_union : (⋃ jk, G_jk jk) =
            (coordSplitEquiv p) ⁻¹' ((⋃ j, D_fin j) ×ˢ (⋃ k, E_fin k)) := by
          ext z
          simp only [G_jk, Set.mem_iUnion, Set.mem_preimage, coordSplitEquiv_apply, Set.mem_prod,
            Prod.exists]
          exact ⟨fun ⟨j, k, hj, hk⟩ ↦ ⟨⟨j, hj⟩, ⟨k, hk⟩⟩, fun ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ ↦ ⟨j, k, hj, hk⟩⟩
        have hG_sum :
            (∑ j, ∑ k, Q₀.real (G_jk (j, k))) =
              Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D_fin j) ×ˢ (⋃ k, E_fin k))) := by
          rw [← Fintype.sum_prod_type' (fun j k ↦ Q₀.real (G_jk (j, k))), ← hG_union]
          have hiU : Q₀ (⋃ jk, G_jk jk) = ∑ jk, Q₀ (G_jk jk) := by
            rw [measure_iUnion hG_disj hG_meas, tsum_fintype]
          simp only [measureReal_def, hiU]
          exact (ENNReal.toReal_sum fun jk _ ↦ measure_ne_top Q₀ (G_jk jk)).symm
        change (∑ j, ∑ k, Q₀.real (G_jk (j, k))) +
          (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D_fin j) ×ˢ (⋃ k, E_fin k)))) = 1
        rw [hG_sum]
        ring
      have hshift_sum :
          (∑ α : Fin #p → Fin (2 ^ n), ∑ β : Fin #(pᶜ) → Fin (2 ^ n),
            Q₀.real ((coordSplitEquiv p) ⁻¹' (dyadicBox #p K' n α ×ˢ dyadicBox #(pᶜ) K' n β)) *
              ∑ l : Fin f_card,
                ν.real (F l) * (Real.logb 2 (cellInfDet p f (dyadicBox #p K' n α)
                  (dyadicBox #(pᶜ) K' n β) (F l)) - Real.logb 2 c')) =
          (∑ j, ∑ k, ∑ l,
            Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) * ν.real (F l) *
              Real.logb 2 (cellInfDet p f (D_fin j) (E_fin k) (F l))) +
            (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D_fin j) ×ˢ (⋃ k, E_fin k)))) *
              Real.logb 2 c' - Real.logb 2 c' := by
        rw [← Equiv.sum_comp eD]
        simp_rw [← Equiv.sum_comp eE]
        dsimp only [D_fin, E_fin]
        have hrew1 :
            (∑ j, ∑ k,
              Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) *
                ∑ l : Fin f_card,
                  ν.real (F l) * (Real.logb 2 (cellInfDet p f (D_fin j) (E_fin k) (F l)) -
                    Real.logb 2 c')) =
            (∑ j, ∑ k, ∑ l,
              Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) * ν.real (F l) *
                Real.logb 2 (cellInfDet p f (D_fin j) (E_fin k) (F l))) -
            (∑ j, ∑ k, ∑ l,
              Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) * ν.real (F l)) *
              Real.logb 2 c' := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hrew1]
        have hrem_eq :
            (∑ j, ∑ k, ∑ l,
              Q₀.real ((coordSplitEquiv p) ⁻¹' (D_fin j ×ˢ E_fin k)) * ν.real (F l)) =
            1 - (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D_fin j) ×ˢ (⋃ k, E_fin k)))) := by
          linarith [htotal_prob]
        rw [hrem_eq]
        ring
      rw [hshift_sum]
      linarith
    rw [← lintegral_indicator ((hcube_meas K).prod MeasurableSet.univ), ← hΦ_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hΦ_meas hΦ_mono]
    exact iSup_le hΦ_int_bound
  have hcube_prod_mono : Monotone (fun K : ℕ ↦ cube K ×ˢ (Set.univ : Set W)) :=
    fun K₁ K₂ hK ↦ Set.prod_mono (hcube_mono hK) Subset.rfl
  have hcube_prod_iUnion : (⋃ K : ℕ, cube K ×ˢ (Set.univ : Set W)) = Set.univ := by
    ext zw
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
    have hz : zw.1 ∈ ⋃ K : ℕ, cube K := by rw [hcube_iUnion]; trivial
    exact Set.mem_iUnion.mp hz
  have htot_sup :
      (fun zw ↦ ENNReal.ofReal (h_pos zw)) =
        ⨆ K : ℕ,
          (cube K ×ˢ (Set.univ : Set W)).indicator (fun zw ↦ ENNReal.ofReal (h_pos zw)) := by
    ext zw
    rw [iSup_apply]
    have hmem : zw ∈ ⋃ K : ℕ, cube K ×ˢ (Set.univ : Set W) := by rw [hcube_prod_iUnion]; trivial
    obtain ⟨K₀, hK₀⟩ := Set.mem_iUnion.mp hmem
    refine le_antisymm (le_iSup_of_le K₀ (by simp [hK₀])) (iSup_le fun K ↦ ?_)
    by_cases hK : zw ∈ cube K ×ˢ (Set.univ : Set W) <;> simp [hK]
  rw [htot_sup]
  conv_lhs => arg 2; ext zw; rw [iSup_apply]
  rw [lintegral_iSup
    (f := fun K zw ↦
      (cube K ×ˢ (Set.univ : Set W)).indicator (fun zw' ↦ ENNReal.ofReal (h_pos zw')) zw)
    (fun K ↦ (ENNReal.measurable_ofReal.comp hh_meas).indicator
      ((hcube_meas K).prod MeasurableSet.univ))
    (fun K₁ K₂ hK zw ↦
      Set.indicator_le_indicator_of_subset (hcube_prod_mono hK) (fun _ ↦ zero_le) zw)]
  refine iSup_le fun K ↦ ?_
  rw [lintegral_indicator ((hcube_meas K).prod MeasurableSet.univ)]
  exact hcube_K_bound K

end MonotoneConvergenceBound

end Papers.arxiv_2109_01968
