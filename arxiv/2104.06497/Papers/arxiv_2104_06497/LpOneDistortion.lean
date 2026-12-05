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

public import Papers.arxiv_2104_06497.EmbeddingModuli

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Weak Noncompactness Bound and James's $\ell_1$ Distortion Dichotomy

This module formalizes Lemma 2.6(iii) (`\label{i3:2.1.2}`) and James's $\ell_1$ distortion
dichotomy from Chen, Kania, and Ruan, *Quantifying shrinking and boundedly complete bases*
(`arXiv:2104.06497v1`), under standard Lean axioms:

1. **Weak-cluster noncompactness bound (`\label{i3:2.1.2}`)**:
   `Papers.«arxiv-2104.06497».isoEmbedMeasure_lp_one_le_weakClusterNoncompactness` proves
   $\alpha_{\ell_1}(X) \le \mathrm{wck}_X(B_X)$ for every real Banach space $X$, using
   non-reflexivity of $\ell_1$ (`lp.not_surjective_inclusionInDoubleDual_one`) and the
   unit-ball dichotomy `NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive`.
2. **James's $\ell_1$ distortion dichotomy**:
   `Papers.«arxiv-2104.06497».isoEmbedMeasure_lp_one_eq_zero_or_one` proves
   $\alpha_{\ell_1}(X) \in \{0, 1\}$ for every real Banach space $X$, constructing arbitrarily
   tight $(1 + \varepsilon)$-isometric block-basic copies of $\ell_1$ whenever
   $\alpha_{\ell_1}(X) > 0$.

## Main declarations

* `Papers.«arxiv-2104.06497».isoEmbedMeasure_lp_one_le_weakClusterNoncompactness`:
  for any real Banach space `X`, `isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
  NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1)`.
* `Papers.«arxiv-2104.06497».isoEmbedMeasure_lp_one_eq_zero_or_one`:
  for any real Banach space `X`, `isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X = 0 ∨
  isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06497

open Filter Function Metric NormedSpace Set Topology
open scoped ENNReal NNReal lp

/-! ### Weak Noncompactness Bound for `ℓ_1` Embeddings -/

/-- **Inequality `α_{ℓ_1}(X) ≤ wck_X(B_X)`**: for any real Banach space `X`, the `ℓ_1`
isomorphic-embedding modulus is bounded above by the sequential weak-star cluster-point measure of
weak noncompactness of the closed unit ball of `X`. -/
theorem isoEmbedMeasure_lp_one_le_weakClusterNoncompactness
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  rcases eq_or_lt_of_le
      (isoEmbedMeasure_nonneg (𝕜 := ℝ) (Y := lp (fun _ : ℕ ↦ ℝ) 1) (X := X))
    with h0 | hpos
  · rw [← h0]
    exact NormedSpace.weakClusterNoncompactness_nonneg
  · have hnot_all_empty :
        ¬ ∀ M : Submodule ℝ X, IsEmpty (lp (fun _ : ℕ ↦ ℝ) 1 ≃L[ℝ] M) :=
      mt isoEmbedMeasure_eq_zero_iff_forall_isEmpty.mpr hpos.ne'
    push Not at hnot_all_empty
    obtain ⟨M, ⟨e⟩⟩ := hnot_all_empty
    have hM_closed : IsClosed (M : Set X) :=
      isClosed_submodule_of_continuousLinearEquiv e
    have hnot_refl : ¬ Function.Surjective (inclusionInDoubleDual ℝ X) := fun hX ↦
      lp.not_surjective_inclusionInDoubleDual_one
        (e.surjective_inclusionInDoubleDual_iff.mpr
          (M.surjective_inclusionInDoubleDual hM_closed hX))
    rw [NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnot_refl]
    exact isoEmbedMeasure_le_one

/-! ### Finite-Support Block Helpers and James's `ℓ_1` Distortion Theorem -/

private def finsuppToLpOne : (ℕ →₀ ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  Finsupp.linearCombination ℝ fun i ↦ lp.single 1 i (1 : ℝ)

private lemma finsuppToLpOne_apply (z : ℕ →₀ ℝ) (j : ℕ) :
    finsuppToLpOne z j = z j := by
  classical
  change lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j
    (∑ i ∈ z.support, z i • lp.single 1 i (1 : ℝ)) = z j
  rw [map_sum]
  simp only [lp.evalCLM_apply, ← lp.single_smul, smul_eq_mul, mul_one, lp.single_apply,
    Pi.single_apply]
  by_cases hj : j ∈ z.support
  · simp [hj]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hji ↦ by
        subst hji; exact (hj hi).elim,
      Finsupp.notMem_support_iff.mp hj]

private lemma finsuppToLpOne_single (m : ℕ) (r : ℝ) :
    finsuppToLpOne (Finsupp.single m r) = lp.single 1 m r := by
  simp [finsuppToLpOne, ← lp.single_smul]

private lemma norm_add_lp_one_of_disjoint {u v : lp (fun _ : ℕ ↦ ℝ) 1}
    (hdisj : ∀ i : ℕ, u i = 0 ∨ v i = 0) :
    ‖u + v‖ = ‖u‖ + ‖v‖ := by
  have hpt : (fun i : ℕ ↦ ‖(u + v) i‖) = fun i ↦ ‖u i‖ + ‖v i‖ := by
    ext i
    rcases hdisj i with hu | hv
    · simp [hu]
    · simp [hv]
  have h1 := lp.hasSum_norm_one (u + v)
  rw [hpt] at h1
  exact h1.unique ((lp.hasSum_norm_one u).add (lp.hasSum_norm_one v))

private lemma sum_smul_finsupp_eq_zero_of_le
    {N : ℕ → ℕ} (hN : ∀ k : ℕ, N k < N (k + 1))
    {z : ℕ → ℕ →₀ ℝ} (hz_above : ∀ k : ℕ, ∀ {i : ℕ}, N (k + 1) ≤ i → z k i = 0)
    (a : ℕ → ℝ) :
    ∀ (M : ℕ) {i : ℕ}, N M ≤ i → (∑ k ∈ Finset.range M, a k • z k) i = 0 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    intro i hi
    rw [Finset.sum_range_succ, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      ih ((hN M).le.trans hi), hz_above M hi, mul_zero, zero_add]

private lemma sum_smul_finsupp_eq_zero_of_lt
    {N : ℕ → ℕ} (hN : ∀ k : ℕ, N 0 ≤ N k)
    {z : ℕ → ℕ →₀ ℝ} (hz_below : ∀ k : ℕ, ∀ {i : ℕ}, i < N k → z k i = 0)
    (a : ℕ → ℝ) :
    ∀ (M : ℕ) {i : ℕ}, i < N 0 → (∑ k ∈ Finset.range M, a k • z k) i = 0 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    intro i hi
    rw [Finset.sum_range_succ, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      ih hi, hz_below M (lt_of_lt_of_le hi (hN M)), mul_zero, zero_add]

private lemma norm_finsuppToLpOne_sum_smul
    {N : ℕ → ℕ} (hN : ∀ k : ℕ, N k < N (k + 1))
    {z : ℕ → ℕ →₀ ℝ}
    (hz_below : ∀ k : ℕ, ∀ {i : ℕ}, i < N k → z k i = 0)
    (hz_above : ∀ k : ℕ, ∀ {i : ℕ}, N (k + 1) ≤ i → z k i = 0)
    (hz_norm : ∀ k : ℕ, ‖finsuppToLpOne (z k)‖ = 1)
    (a : ℕ → ℝ) (M : ℕ) :
    ‖finsuppToLpOne (∑ k ∈ Finset.range M, a k • z k)‖ =
      ∑ k ∈ Finset.range M, |a k| := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_smul]
    have hdisj : ∀ i : ℕ,
        finsuppToLpOne (∑ k ∈ Finset.range M, a k • z k) i = 0 ∨
          (a M • finsuppToLpOne (z M)) i = 0 := by
      intro i
      rcases le_or_gt (N M) i with hi | hi
      · exact Or.inl
          ((finsuppToLpOne_apply _ i).trans
            (sum_smul_finsupp_eq_zero_of_le hN hz_above a M hi))
      · refine Or.inr ?_
        change a M * finsuppToLpOne (z M) i = 0
        rw [finsuppToLpOne_apply, hz_below M hi, mul_zero]
    rw [norm_add_lp_one_of_disjoint hdisj, ih, norm_smul, Real.norm_eq_abs,
      hz_norm M, mul_one]

private lemma exists_block_sequence_of_op_bounds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK_pos : 0 < K)
    (T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] X) (hT1 : ‖T‖ ≤ 1)
    (hT_low : ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, (1 - ε) * K * ‖x‖ ≤ ‖T x‖) :
    ∃ (L : ℝ) (z : ℕ → ℕ →₀ ℝ), 0 < L ∧
      (∀ k : ℕ, ‖T (finsuppToLpOne (z k))‖ ≤ L / (1 - ε)) ∧
      (∀ (a : ℕ → ℝ) (M : ℕ),
        (1 - ε) * L * (∑ k ∈ Finset.range M, |a k|) ≤
          ‖∑ k ∈ Finset.range M, a k • T (finsuppToLpOne (z k))‖) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hprod_pos : 0 < (1 - ε) * K := mul_pos h1ε_pos hK_pos
  let F : ℕ → Set (ℕ →₀ ℝ) := fun m ↦
    { w : ℕ →₀ ℝ | (∀ i < m, w i = 0) ∧ ‖finsuppToLpOne w‖ = 1 }
  have hF_single (m : ℕ) : Finsupp.single m (1 : ℝ) ∈ F m := by
    refine ⟨fun i hi ↦ Finsupp.single_eq_of_ne (by omega), ?_⟩
    rw [finsuppToLpOne_single, lp.norm_single zero_lt_one, norm_one]
  have hF_ne (m : ℕ) : (F m).Nonempty := ⟨Finsupp.single m 1, hF_single m⟩
  let lam : ℕ → ℝ := fun m ↦ sInf ((fun w ↦ ‖T (finsuppToLpOne w)‖) '' F m)
  have hlam_bddBelow (m : ℕ) :
      BddBelow ((fun w ↦ ‖T (finsuppToLpOne w)‖) '' F m) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  have hlam_low (m : ℕ) : (1 - ε) * K ≤ lam m := by
    refine le_csInf ((hF_ne m).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa only [hw.2, mul_one] using hT_low (finsuppToLpOne w)
  have hlam_le_one (m : ℕ) : lam m ≤ 1 := by
    calc lam m ≤ ‖T (finsuppToLpOne (Finsupp.single m 1))‖ :=
          csInf_le (hlam_bddBelow m) ⟨Finsupp.single m 1, hF_single m, rfl⟩
      _ ≤ ‖T‖ * ‖finsuppToLpOne (Finsupp.single m 1)‖ := T.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hT1 (hF_single m).2.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set L : ℝ := ⨆ m : ℕ, lam m
  have hlam_bddAbove : BddAbove (Set.range lam) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact hlam_le_one m⟩
  have hL_pos : 0 < L :=
    hprod_pos.trans_le ((hlam_low 0).trans (le_ciSup hlam_bddAbove 0))
  have hL_lt : (1 - ε) * L < L := mul_lt_of_lt_one_left hL_pos (by linarith)
  obtain ⟨m₀, hm₀⟩ := (lt_ciSup_iff hlam_bddAbove).mp hL_lt
  have hex_block (m : ℕ) : ∃ w ∈ F m, ‖T (finsuppToLpOne w)‖ ≤ L / (1 - ε) := by
    have hdiv : L < L / (1 - ε) :=
      (lt_div_iff₀ h1ε_pos).mpr (mul_lt_of_lt_one_right hL_pos (by linarith))
    obtain ⟨_, ⟨w, hw, rfl⟩, hw_lt⟩ :=
      (csInf_lt_iff (hlam_bddBelow m) ((hF_ne m).image _)).mp
        ((le_ciSup hlam_bddAbove m).trans_lt hdiv)
    exact ⟨w, hw, hw_lt.le⟩
  choose pickZ hpickZ_mem hpickZ_norm using hex_block
  let nextM : ℕ → ℕ := fun m ↦ max (m + 1) ((pickZ m).support.sup id + 1)
  let N : ℕ → ℕ := fun k ↦ Nat.rec m₀ (fun _ prev ↦ nextM prev) k
  let z : ℕ → ℕ →₀ ℝ := fun k ↦ pickZ (N k)
  have hN_lt (k : ℕ) : N k < N (k + 1) :=
    Nat.lt_succ_self (N k) |>.trans_le (le_max_left _ _)
  have hm₀_le_N : ∀ k : ℕ, N 0 ≤ N k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hN_lt k).le
  have hz_below (k : ℕ) {i : ℕ} (hi : i < N k) : z k i = 0 :=
    (hpickZ_mem (N k)).1 i hi
  have hz_above (k : ℕ) {i : ℕ} (hi : N (k + 1) ≤ i) : z k i = 0 := by
    have hsup : (z k).support.sup id + 1 ≤ i := (le_max_right _ _).trans hi
    by_contra hne
    have hle : i ≤ (z k).support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    omega
  have hz_norm (k : ℕ) : ‖finsuppToLpOne (z k)‖ = 1 := (hpickZ_mem (N k)).2
  refine ⟨L, z, hL_pos, fun k ↦ hpickZ_norm (N k), fun a M ↦ ?_⟩
  set s : ℝ := ∑ k ∈ Finset.range M, |a k|
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · rw [← hs0, mul_zero]; exact norm_nonneg _
  · let w : ℕ →₀ ℝ := s⁻¹ • ∑ k ∈ Finset.range M, a k • z k
    have hw_mem : w ∈ F m₀ := ⟨fun i hi ↦ by
        rw [Finsupp.smul_apply, smul_eq_mul,
          sum_smul_finsupp_eq_zero_of_lt hm₀_le_N hz_below a M hi, mul_zero],
      by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
           norm_finsuppToLpOne_sum_smul hN_lt hz_below hz_above hz_norm,
           inv_mul_cancel₀ hs_pos.ne']⟩
    have hTw : T (finsuppToLpOne w) =
        s⁻¹ • ∑ k ∈ Finset.range M, a k • T (finsuppToLpOne (z k)) := by
      simp only [w, map_smul, map_sum]
    have h1 : (1 - ε) * L ≤ s⁻¹ * ‖∑ k ∈ Finset.range M, a k • T (finsuppToLpOne (z k))‖ :=
      calc (1 - ε) * L ≤ lam m₀ := hm₀.le
        _ ≤ ‖T (finsuppToLpOne w)‖ := csInf_le (hlam_bddBelow m₀) ⟨w, hw_mem, rfl⟩
        _ = s⁻¹ * ‖∑ k ∈ Finset.range M, a k • T (finsuppToLpOne (z k))‖ := by
            rw [hTw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
    exact (le_inv_mul_iff₀ hs_pos).mp h1 |>.trans_eq' (mul_comm _ _)

/-- **James's `ℓ_1` Distortion Theorem**: for every real Banach space `X`, the isomorphic-embedding
modulus `isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X` is either `0` (when `X` contains no subspace
isomorphic to `ℓ_1`) or `1` (whenever `X` contains an isomorphic copy of `ℓ_1`, `X` contains
`(1 + ε)`-isometric copies of `ℓ_1` for every `ε > 0`). -/
theorem isoEmbedMeasure_lp_one_eq_zero_or_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X = 0 ∨
      isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  set K : ℝ := isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X
  rcases eq_or_lt_of_le
      (isoEmbedMeasure_nonneg (𝕜 := ℝ) (Y := lp (fun _ : ℕ ↦ ℝ) 1) (X := X))
    with hK0 | hK_pos
  · exact Or.inl hK0.symm
  refine Or.inr (le_antisymm isoEmbedMeasure_le_one ?_)
  suffices hall : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) ^ 2 ≤ K by
    by_contra hlt1; push Not at hlt1
    have hK_le1 : K ≤ 1 := isoEmbedMeasure_le_one
    set δ : ℝ := (1 - K) / 3
    have hsq := hall δ (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    dsimp only [δ] at hsq; nlinarith
  intro ε hε0 hε1
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hprod_pos : 0 < (1 - ε) * K := mul_pos h1ε_pos hK_pos
  obtain ⟨T, hT1, hT_low⟩ := exists_op_bounds_of_lt_isoEmbedMeasure hprod_pos
    (mul_lt_of_lt_one_left hK_pos (by linarith))
  obtain ⟨L, z, hL_pos, hz_T_le, hsum_T_low⟩ :=
    exists_block_sequence_of_op_bounds hε0 hε1 hK_pos T hT1 hT_low
  let C : ℝ := L / (1 - ε)
  have hC_pos : 0 < C := div_pos hL_pos h1ε_pos
  have hsummable (a : lp (fun _ : ℕ ↦ ℝ) 1) :
      Summable fun k ↦ a k • T (finsuppToLpOne (z k)) :=
    ((lp.hasSum_norm_one a).summable.mul_left C).of_norm_bounded fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hz_T_le k) (abs_nonneg _)
  let U_lin : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] X :=
    { toFun := fun a ↦ ∑' k, a k • T (finsuppToLpOne (z k))
      map_add' := fun a₁ a₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsummable a₁).tsum_add (hsummable a₂)
      map_smul' := fun r a ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsummable a).tsum_const_smul r }
  let U : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] X := U_lin.mkContinuous C fun a ↦
    tsum_of_norm_bounded ((lp.hasSum_norm_one a).mul_left C) fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hz_T_le k) (abs_nonneg _)
  have hU_norm : ‖U‖ ≤ C := U_lin.mkContinuous_norm_le hC_pos.le _
  have hU_low (a : lp (fun _ : ℕ ↦ ℝ) 1) : (1 - ε) * L * ‖a‖ ≤ ‖U a‖ := by
    have ha_abs : HasSum (fun k ↦ |a k|) ‖a‖ := by
      simpa only [Real.norm_eq_abs] using lp.hasSum_norm_one a
    exact le_of_tendsto_of_tendsto (ha_abs.tendsto_sum_nat.const_mul ((1 - ε) * L))
      (hsummable a).hasSum.tendsto_sum_nat.norm (Eventually.of_forall (hsum_T_low a))
  let S : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] X := ((1 - ε) / L) • U
  have hS_norm : ‖S‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h1ε_pos hL_pos)]
    exact (mul_le_mul_of_nonneg_left hU_norm (div_pos h1ε_pos hL_pos).le).trans_eq
      (by dsimp only [C]; field_simp [hL_pos.ne', h1ε_pos.ne'])
  have hS_low (a : lp (fun _ : ℕ ↦ ℝ) 1) : (1 - ε) ^ 2 * ‖a‖ ≤ ‖S a‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h1ε_pos hL_pos)]
    exact (by field_simp [hL_pos.ne'] :
      (1 - ε) ^ 2 * ‖a‖ = ((1 - ε) / L) * ((1 - ε) * L * ‖a‖)).trans_le
      (mul_le_mul_of_nonneg_left (hU_low a) (div_pos h1ε_pos hL_pos).le)
  exact le_isoEmbedMeasure_of_op_bounds S hS_norm (pow_pos h1ε_pos 2) hS_low

end Papers.arxiv_2104_06497
