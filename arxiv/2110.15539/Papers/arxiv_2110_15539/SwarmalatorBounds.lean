module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.SwarmalatorDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic

/-!
# Section 2.2: Cluster Variance Identities, Minimal-Distance Bounds, and Barrier Lemma

Defines cluster quadratic variance `clusterVar`, the backward-propagation threshold
`swarmMinDistLowerBound` (`δ̃₁ > 0`), the cluster contradiction lemma `clusterVar_contradiction`,
interval crossing/gap utilities (`exists_last_crossing`, `exists_closed_cluster`, `stay_of_gap`),
and the finite-supremum derivative barrier `sup_le_of_deriv_nonpos_Icc` (`arXiv:2110.15539v1`,
Section 2.2).
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

/-- Pairwise quadratic variance `(1 / 4) ∑_{i, b ∈ C} ‖x i - x b‖ ^ 2` of a particle subset `C`. -/
noncomputable def clusterVar {N d : ℕ} (C : Finset (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 4 : ℝ) * ∑ i ∈ C, ∑ b ∈ C, ‖x i - x b‖ ^ 2

lemma clusterVar_def {N d : ℕ} (C : Finset (Fin N)) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    clusterVar C x = (1 / 4 : ℝ) * ∑ i ∈ C, ∑ b ∈ C, ‖x i - x b‖ ^ 2 := by rfl

lemma continuous_clusterVar {N d : ℕ} (C : Finset (Fin N)) :
    Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ clusterVar C x) := by
  classical
  have hsum : ∀ (u : Finset (Fin N)) (f : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ),
      (∀ a ∈ u, Continuous (f a)) → Continuous (fun x ↦ ∑ a ∈ u, f a x) := by
    intro u f hf; induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  exact continuous_const.mul (hsum C _ fun i _ ↦ hsum C _ fun b _ ↦
    ((continuous_apply i).sub (continuous_apply b)).norm.pow 2)

lemma hasDerivAt_clusterVar {N d : ℕ} (C : Finset (Fin N))
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {v : Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hX : ∀ i ∈ C, HasDerivAt (fun s ↦ X s i) (v i) t) :
    HasDerivAt (fun s ↦ clusterVar C (X s)) (∑ i ∈ C, ∑ b ∈ C, ⟪X t i - X t b, v i⟫) t := by
  have hd_pair : ∀ i ∈ C, ∀ b ∈ C,
      HasDerivAt (fun s ↦ ‖X s i - X s b‖ ^ 2) (2 * ⟪X t i - X t b, v i - v b⟫) t :=
    fun i hi b hb ↦
      (((hX i hi).sub (hX b hb)).inner ℝ ((hX i hi).sub (hX b hb))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
      |>.congr_deriv (by
        simp only [Pi.sub_apply]; rw [real_inner_comm (v i - v b) (X t i - X t b), ← two_mul])
  have hsum : HasDerivAt (fun s ↦ ∑ i ∈ C, ∑ b ∈ C, ‖X s i - X s b‖ ^ 2)
      (∑ i ∈ C, ∑ b ∈ C, 2 * ⟪X t i - X t b, v i - v b⟫) t :=
    HasDerivAt.fun_sum fun i hi ↦ HasDerivAt.fun_sum fun b hb ↦ hd_pair i hi b hb
  refine (hsum.const_mul (1 / 4 : ℝ)).congr_deriv ?_
  have hswap : ∑ i ∈ C, ∑ b ∈ C, ⟪X t i - X t b, v b⟫ =
      -(∑ i ∈ C, ∑ b ∈ C, ⟪X t i - X t b, v i⟫) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_neg_left, neg_sub]
  simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]; ring

lemma sum_inner_cluster_symm {N d : ℕ} (C : Finset (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (K : Fin N → Fin N → ℝ)
    (hK : ∀ i ∈ C, ∀ j ∈ C, K i j = K j i) :
    (∑ i ∈ C, ∑ b ∈ C, ⟪x i - x b, ∑ j ∈ C.erase i, K i j • (x j - x i)⟫) =
      -((C.card : ℝ) / 2) * ∑ i ∈ C, ∑ j ∈ C.erase i, K i j * ‖x i - x j‖ ^ 2 := by
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ ∑ b ∈ C, (x i - x b)
  have hu : ∀ i j, u i - u j = (C.card : ℝ) • (x i - x j) := fun i j ↦ by
    dsimp [u]; rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun _ _ ↦
      sub_sub_sub_cancel_right _ _ _, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hlhs : (∑ i ∈ C, ∑ b ∈ C, ⟪x i - x b, ∑ j ∈ C.erase i, K i j • (x j - x i)⟫) =
      ∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u i, x j - x i⟫ := Finset.sum_congr rfl fun i hi ↦ by
    rw [← sum_inner]; change ⟪u i, ∑ j ∈ C.erase i, K i j • (x j - x i)⟫ = _
    rw [inner_sum, ← Finset.add_sum_erase C (fun j ↦ K i j * ⟪u i, x j - x i⟫) hi,
      sub_self, inner_zero_right, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  have hswap : (∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u i, x j - x i⟫) =
      -(∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u j, x j - x i⟫) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hK i hi j hj, ← neg_sub (x i) (x j), inner_neg_right]; ring
  have h2 : 2 * (∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u i, x j - x i⟫) =
      -(C.card : ℝ) * ∑ i ∈ C, ∑ j ∈ C.erase i, K i j * ‖x i - x j‖ ^ 2 := by
    have hsum2 : 2 * (∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u i, x j - x i⟫) =
        ∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u i - u j, x j - x i⟫ := by
      rw [two_mul]; conv_lhs => rhs; rw [hswap]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [inner_sub_left]; ring
    have hnorm : (∑ i ∈ C, ∑ j ∈ C, K i j * ⟪u i - u j, x j - x i⟫) =
        -(C.card : ℝ) * ∑ i ∈ C, ∑ j ∈ C, K i j * ‖x i - x j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hu i j, inner_smul_left, RCLike.conj_to_real, ← neg_sub (x i) (x j), inner_neg_right,
        real_inner_self_eq_norm_sq]; ring
    rw [hsum2, hnorm]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase C (fun j ↦ K i j * ‖x i - x j‖ ^ 2) hi, sub_self, norm_zero, sq,
      mul_zero, mul_zero, zero_add]
  rw [hlhs]; linarith

/-- One step of the backward-propagation lower-bound recursion for minimal inter-particle
distance. -/
noncomputable def nextDeltaNum {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : ℝ :=
  let M := (N : ℝ) ^ 2 * ((∑ i, ‖S.w i‖) + S.Ma * δ ^ (1 - S.α) + S.Mr * δ ^ (1 - S.β)) + 1
  min (min (minDist X₀) (δ / 3))
    (min ((S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α))) ((S.mr / (2 * N * M)) ^ (1 / (S.β - 1))))

/-- Recursive sequence `δ̃_k` for the backward-propagation distance estimate. -/
noncomputable def minDistStep {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => nextDeltaNum S X₀ 1 / (2 * N)
  | k + 1 => nextDeltaNum S X₀ (minDistStep S X₀ k) / (2 * N)

/-- Explicit positive lower-bound constant `δ̃₁ > 0` for `minDist (X t)`. -/
noncomputable def swarmMinDistLowerBound {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ := minDistStep S X₀ (numPairs N - 1)

lemma nextDeltaNum_def {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    let M := (N : ℝ) ^ 2 * ((∑ i, ‖S.w i‖) + S.Ma * δ ^ (1 - S.α) + S.Mr * δ ^ (1 - S.β)) + 1
    nextDeltaNum S X₀ δ = min (min (minDist X₀) (δ / 3))
      (min ((S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α)))
        ((S.mr / (2 * N * M)) ^ (1 / (S.β - 1)))) := by rfl

lemma minDistStep_zero {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    minDistStep S X₀ 0 = nextDeltaNum S X₀ 1 / (2 * N) := by rfl

lemma minDistStep_succ {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    minDistStep S X₀ (k + 1) = nextDeltaNum S X₀ (minDistStep S X₀ k) / (2 * N) := by rfl

lemma swarmMinDistLowerBound_def {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    swarmMinDistLowerBound S X₀ = minDistStep S X₀ (numPairs N - 1) := by rfl

lemma nextDeltaNum_pos {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) {δ : ℝ} (hδ : 0 < δ) :
    0 < nextDeltaNum S X₀ δ := by
  dsimp [nextDeltaNum]
  have hN := S.N_pos; have hMa := S.Ma_pos; have hMr := S.Mr_pos; have hmr := S.hmr
  have hw : 0 ≤ ∑ i : Fin N, ‖S.w i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h1 : 0 ≤ S.Ma * δ ^ (1 - S.α) := mul_nonneg hMa.le (Real.rpow_pos_of_pos hδ _).le
  have h2 : 0 ≤ S.Mr * δ ^ (1 - S.β) := mul_nonneg hMr.le (Real.rpow_pos_of_pos hδ _).le
  have hM : 0 < (N : ℝ) ^ 2 * ((∑ i, ‖S.w i‖) + S.Ma * δ ^ (1 - S.α) + S.Mr * δ ^ (1 - S.β)) + 1 :=
    by positivity
  exact lt_min (lt_min hX₀ (by positivity))
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))

lemma minDistStep_pos {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) (k : ℕ) :
    0 < minDistStep S X₀ k := by
  have h2N : 0 < 2 * (N : ℝ) := mul_pos two_pos S.N_pos
  induction k with
  | zero => exact div_pos (nextDeltaNum_pos S hX₀ one_pos) h2N
  | succ k ih => exact div_pos (nextDeltaNum_pos S hX₀ ih) h2N

lemma swarmMinDistLowerBound_pos {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) :
    0 < swarmMinDistLowerBound S X₀ := by exact minDistStep_pos S hX₀ (numPairs N - 1)

lemma swarmMinDistLowerBound_le_minDist {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀) :
    swarmMinDistLowerBound S X₀ ≤ minDist X₀ := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast S.hN
  have h2N : (1 : ℝ) ≤ 2 * N := by linarith
  dsimp [swarmMinDistLowerBound]; cases numPairs N - 1 with
  | zero =>
    exact (div_le_self (nextDeltaNum_pos S hX₀ one_pos).le h2N).trans
      ((min_le_left _ _).trans (min_le_left _ _))
  | succ k =>
    exact (div_le_self (nextDeltaNum_pos S hX₀ (minDistStep_pos S hX₀ k)).le h2N).trans
      ((min_le_left _ _).trans (min_le_left _ _))

lemma clusterVar_contradiction {N d : ℕ} (S : SwarmalatorCoupling N d)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : 0 < minDist X₀)
    {T t_a t₁ δ_ext : ℝ} (hta0 : 0 ≤ t_a) (hta1 : t_a < t₁) (ht1T : t₁ ≤ T) (hδ_ext : 0 < δ_ext)
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hX_cont : ContinuousOn X (Icc 0 T)) (hX_nc : ∀ t ∈ Icc 0 T, IsNoncollisional (X t))
    (hX_ode : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) t)
    (C : Finset (Fin N)) {i₀ j₀ : Fin N} (hi₀ : i₀ ∈ C) (hj₀ : j₀ ∈ C) (hij₀ : i₀ ≠ j₀)
    (h_att : ‖X t_a i₀ - X t_a j₀‖ = nextDeltaNum S X₀ δ_ext)
    (h_int_all : ∀ s ∈ Icc t_a t₁, ∀ a ∈ C, ∀ b ∈ C, ‖X s a - X s b‖ ≤ nextDeltaNum S X₀ δ_ext)
    (h_ext_all : ∀ s ∈ Icc t_a t₁, ∀ a ∈ C, ∀ c ∉ C, δ_ext ≤ ‖X s a - X s c‖)
    (h_t1_lt : ∀ a ∈ C, ∀ b ∈ C, ‖X t₁ a - X t₁ b‖ < nextDeltaNum S X₀ δ_ext / (2 * N)) :
    False := by
  let δ_star := nextDeltaNum S X₀ δ_ext; have hδ_pos := nextDeltaNum_pos S hX₀ hδ_ext
  let B_f := (∑ i, ‖S.w i‖) + S.Ma * δ_ext ^ (1 - S.α) + S.Mr * δ_ext ^ (1 - S.β)
  let M_ext := (N : ℝ) ^ 2 * B_f + 1
  have hB0 : 0 ≤ S.Ma * δ_ext ^ (1 - S.α) + S.Mr * δ_ext ^ (1 - S.β) :=
    add_nonneg (mul_nonneg S.Ma_pos.le (Real.rpow_pos_of_pos hδ_ext _).le)
      (mul_nonneg S.Mr_pos.le (Real.rpow_pos_of_pos hδ_ext _).le)
  have hBf_nn : 0 ≤ B_f := by
    dsimp [B_f]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (S.w i)]
  have hM_ext : 0 < M_ext := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hBf_nn) one_pos
  have hδ_ma : δ_star ≤ (S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_rc : δ_star ≤ (S.mr / (2 * N * M_ext)) ^ (1 / (S.β - 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hC_card : 2 ≤ C.card := Finset.one_lt_card.2 ⟨i₀, hi₀, j₀, hj₀, hij₀⟩
  have hsub_T : Icc t_a t₁ ⊆ Icc 0 T := fun s hs ↦ ⟨hta0.trans hs.1, hs.2.trans ht1T⟩
  have hΦ_mono : MonotoneOn (fun s ↦ clusterVar C (X s)) (Icc t_a t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t_a t₁)
      ((continuous_clusterVar C).comp_continuousOn (hX_cont.mono hsub_T)) (fun s hs ↦ ?_)
      fun s hs ↦ ?_
    · rw [interior_Icc] at hs; exact (hasDerivAt_clusterVar C fun i _ ↦
        hX_ode s ⟨hta0.trans_lt hs.1, hs.2.trans_le ht1T⟩ i).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs; have hs_oo : s ∈ Ioo 0 T := ⟨hta0.trans_lt hs.1, hs.2.trans_le ht1T⟩
      have hs_cc : s ∈ Icc t_a t₁ := ⟨hs.1.le, hs.2.le⟩
      rw [(hasDerivAt_clusterVar C fun i _ ↦ hX_ode s hs_oo i).deriv]
      have hij_mem : (i₀, j₀) ∈ C ×ˢ C := Finset.mem_product.2 ⟨hi₀, hj₀⟩
      obtain ⟨⟨p₁, p₂⟩, hp_mem, hDC_eq⟩ :=
        Finset.exists_mem_eq_sup' ⟨(i₀, j₀), hij_mem⟩ fun p : Fin N × Fin N ↦ ‖X s p.1 - X s p.2‖
      set D_C := (C ×ˢ C).sup' ⟨(i₀, j₀), hij_mem⟩ fun p ↦ ‖X s p.1 - X s p.2‖
      have hp₁ := (Finset.mem_product.1 hp_mem).1; have hp₂ := (Finset.mem_product.1 hp_mem).2
      have hnc_s := isNoncollisional_iff.1 (hX_nc s (Ioo_subset_Icc_self hs_oo))
      have hDC_pos : 0 < D_C := (norm_pos_iff.2 (sub_ne_zero.2 (hnc_s i₀ j₀ hij₀))).trans_le
        (Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X s p.1 - X s p.2‖) hij_mem)
      have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
        subst heq; rw [hDC_eq, sub_self, norm_zero] at hDC_pos; exact lt_irrefl 0 hDC_pos
      let K : Fin N → Fin N → ℝ := fun i j ↦ S.Ψa (Θ s j - Θ s i) * ‖X s j - X s i‖ ^ (-S.α) -
        S.Ψr (Θ s j - Θ s i) * ‖X s j - X s i‖ ^ (-S.β)
      have hK_sym : ∀ i ∈ C, ∀ j ∈ C, K i j = K j i := fun i _ j _ ↦ by
        dsimp [K]; rw [show Θ s i - Θ s j = -(Θ s j - Θ s i) by ring,
          S.hΨa_even, S.hΨr_even, norm_sub_rev]
      let f_ext : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
        S.w i + ((1 : ℝ) / N) • ∑ j ∈ Finset.univ \ C, K i j • (X s j - X s i)
      have hsplit : ∀ i ∈ C, swarmPosDeriv S (X s) (Θ s) i =
          f_ext i + ((1 : ℝ) / N) • ∑ j ∈ C.erase i, K i j • (X s j - X s i) := fun i hi ↦ by
        have hunion : Finset.univ.erase i = C.erase i ∪ (Finset.univ \ C) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and,
            Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun hne ↦ if hj : j ∈ C then Or.inl ⟨hne, hj⟩ else Or.inr hj,
            fun h ↦ h.elim And.left fun hj hji ↦ hj (hji ▸ hi)⟩
        have hdisj : Disjoint (C.erase i) (Finset.univ \ C) := Finset.disjoint_left.2
          fun j hj1 hj2 ↦ (Finset.mem_sdiff.1 hj2).2 (Finset.mem_erase.1 hj1).2
        rw [swarmPosDeriv_def]; dsimp only [f_ext]
        rw [hunion, Finset.sum_union hdisj, smul_add]; abel
      have hf_norm : ∀ i ∈ C, ‖f_ext i‖ ≤ B_f := fun i hi ↦ by
        have hpt : ∀ j ∈ Finset.univ \ C, ‖K i j • (X s j - X s i)‖ ≤
            S.Ma * δ_ext ^ (1 - S.α) + S.Mr * δ_ext ^ (1 - S.β) := fun j hj ↦ by
          have hr_ge : δ_ext ≤ ‖X s j - X s i‖ :=
            norm_sub_rev (X s j) (X s i) ▸ h_ext_all s hs_cc i hi j (Finset.mem_sdiff.1 hj).2
          have hr_pos := hδ_ext.trans_le hr_ge; rw [norm_smul, Real.norm_eq_abs]; dsimp [K]
          have habs : |S.Ψa (Θ s j - Θ s i) * ‖X s j - X s i‖ ^ (-S.α) -
              S.Ψr (Θ s j - Θ s i) * ‖X s j - X s i‖ ^ (-S.β)| ≤
              S.Ma * ‖X s j - X s i‖ ^ (-S.α) + S.Mr * ‖X s j - X s i‖ ^ (-S.β) :=
            (abs_sub _ _).trans (add_le_add
              (by rw [abs_of_nonneg (mul_nonneg (S.hma.le.trans (S.hΨa_mem _).1)
                    (Real.rpow_pos_of_pos hr_pos _).le)]
                  exact mul_le_mul_of_nonneg_right (S.hΨa_mem _).2
                    (Real.rpow_pos_of_pos hr_pos _).le)
              (by rw [abs_of_nonneg (mul_nonneg (S.hmr.le.trans (S.hΨr_mem _).1)
                    (Real.rpow_pos_of_pos hr_pos _).le)]
                  exact mul_le_mul_of_nonneg_right (S.hΨr_mem _).2
                    (Real.rpow_pos_of_pos hr_pos _).le))
          refine (mul_le_mul_of_nonneg_right habs hr_pos.le).trans ?_
          rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add_one hr_pos.ne',
            ← Real.rpow_add_one hr_pos.ne', show -S.α + 1 = 1 - S.α by ring,
            show -S.β + 1 = 1 - S.β by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hδ_ext hr_ge (by linarith [S.hα])) S.Ma_pos.le)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hδ_ext hr_ge (by linarith [S.one_lt_β])) S.Mr_pos.le)
        have hc_le : ((Finset.univ \ C).card : ℝ) ≤ N := by
          exact_mod_cast (Finset.univ \ C).card_le_univ.trans_eq (Fintype.card_fin N)
        have hsum_f := ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
        have h1 := mul_le_mul_of_nonneg_left
          (hsum_f.trans (mul_le_mul_of_nonneg_right hc_le hB0)) (inv_pos.2 S.N_pos).le
        rw [inv_mul_cancel_left₀ S.N_pos.ne'] at h1; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.2 S.N_pos)]; dsimp [B_f]
        linarith [Finset.single_le_sum (f := fun m ↦ ‖S.w m‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)]
      have hc_le : (C.card : ℝ) ≤ N := by
        exact_mod_cast C.card_le_univ.trans_eq (Fintype.card_fin N)
      have hterm_ext : -M_ext * D_C ≤ ∑ i ∈ C, ∑ b ∈ C, ⟪X s i - X s b, f_ext i⟫ := by
        have hsum_ge : ∑ _i ∈ C, ∑ _b ∈ C, (-(D_C * B_f)) ≤
            ∑ i ∈ C, ∑ b ∈ C, ⟪X s i - X s b, f_ext i⟫ :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun b hb ↦ by
            have hm_ib : (i, b) ∈ C ×ˢ C := Finset.mem_product.mpr ⟨hi, hb⟩
            have h1 := Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X s p.1 - X s p.2‖) hm_ib
            have hcs : -⟪X s i - X s b, f_ext i⟫ ≤ ‖X s i - X s b‖ * ‖f_ext i‖ := by
              rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
            linarith [mul_le_mul h1 (hf_norm i hi) (norm_nonneg _) hDC_pos.le]
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum_ge
        have hmul_sq := mul_le_mul_of_nonneg_right (sq_le_sq'
          (by linarith [Nat.cast_nonneg (α := ℝ) C.card]) hc_le) (mul_nonneg hBf_nn hDC_pos.le)
        rw [show (C.card : ℝ) * ((C.card : ℝ) * -(D_C * B_f)) =
          -(C.card : ℝ) ^ 2 * (B_f * D_C) by ring] at hsum_ge
        dsimp [M_ext] at hsum_ge hmul_sq ⊢; linarith
      have hterm_int : S.mr / (2 * N) * D_C ^ (2 - S.β) ≤ ((1 : ℝ) / N) *
          ∑ i ∈ C, ∑ b ∈ C, ⟪X s i - X s b, ∑ j ∈ C.erase i, K i j • (X s j - X s i)⟫ := by
        rw [sum_inner_cluster_symm C (X s) K hK_sym, show ((1 : ℝ) / N) *
            (-((C.card : ℝ) / 2) * ∑ i ∈ C, ∑ j ∈ C.erase i, K i j * ‖X s i - X s j‖ ^ 2) =
          ((C.card : ℝ) / (2 * N)) * ∑ i ∈ C, ∑ j ∈ C.erase i, (-K i j) * ‖X s i - X s j‖ ^ 2 by
            simp_rw [neg_mul, Finset.sum_neg_distrib]; ring]
        have hpt : ∀ i ∈ C, ∀ j ∈ C.erase i,
            (S.mr / 2) * ‖X s i - X s j‖ ^ (2 - S.β) ≤ (-K i j) * ‖X s i - X s j‖ ^ 2 :=
          fun i hi j hj ↦ by
            have hr_pos := norm_pos_iff.2 (sub_ne_zero.2 (hnc_s i j (Finset.mem_erase.1 hj).1.symm))
            have hr_pow : ‖X s i - X s j‖ ^ (S.β - S.α) ≤ S.mr / (2 * S.Ma) := by
              have h1 := Real.rpow_le_rpow hr_pos.le
                ((h_int_all s hs_cc i hi j (Finset.mem_erase.1 hj).2).trans hδ_ma) S.β_sub_α_pos.le
              rwa [← Real.rpow_mul (div_pos S.hmr (mul_pos two_pos S.Ma_pos)).le,
                one_div_mul_cancel S.β_sub_α_pos.ne', Real.rpow_one] at h1
            have hMa_le : S.Ma * ‖X s i - X s j‖ ^ (2 - S.α) ≤
                (S.mr / 2) * ‖X s i - X s j‖ ^ (2 - S.β) := by
              have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow S.Ma_pos.le)
                (Real.rpow_pos_of_pos hr_pos (2 - S.β)).le
              rwa [mul_assoc, ← Real.rpow_add hr_pos, show S.β - S.α + (2 - S.β) = 2 - S.α by ring,
                show S.Ma * (S.mr / (2 * S.Ma)) = S.mr / 2 by field_simp [S.Ma_pos.ne']] at hm
            dsimp [K]; rw [norm_sub_rev (X s j) (X s i), ← Real.rpow_two,
              show (-(S.Ψa (Θ s j - Θ s i) * ‖X s i - X s j‖ ^ (-S.α) -
                S.Ψr (Θ s j - Θ s i) * ‖X s i - X s j‖ ^ (-S.β))) * ‖X s i - X s j‖ ^ (2 : ℝ) =
              S.Ψr (Θ s j - Θ s i) * (‖X s i - X s j‖ ^ (-S.β) * ‖X s i - X s j‖ ^ (2 : ℝ)) -
                S.Ψa (Θ s j - Θ s i) * (‖X s i - X s j‖ ^ (-S.α) * ‖X s i - X s j‖ ^ (2 : ℝ)) by
              ring, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos,
              show -S.β + 2 = 2 - S.β by ring, show -S.α + 2 = 2 - S.α by ring]
            linarith [mul_le_mul_of_nonneg_right (S.hΨr_mem (Θ s j - Θ s i)).1
              (Real.rpow_pos_of_pos hr_pos (2 - S.β)).le,
              mul_le_mul_of_nonneg_right (S.hΨa_mem (Θ s j - Θ s i)).2
                (Real.rpow_pos_of_pos hr_pos (2 - S.α)).le]
        have hnn : ∀ i ∈ C, ∀ j ∈ C.erase i, 0 ≤ (-K i j) * ‖X s i - X s j‖ ^ 2 :=
          fun i hi j hj ↦ (mul_nonneg (half_pos S.hmr).le
            (Real.rpow_nonneg (norm_nonneg _) _)).trans (hpt i hi j hj)
        have hp2_er := Finset.mem_erase.2 ⟨hp_ne.symm, hp₂⟩
        have hp0 : (S.mr / 2) * D_C ^ (2 - S.β) ≤ (-K p₁ p₂) * ‖X s p₁ - X s p₂‖ ^ 2 := by
          rw [hDC_eq]; exact hpt p₁ hp₁ p₂ hp2_er
        have hpsum := hp0.trans <| (Finset.single_le_sum (hnn p₁ hp₁) hp2_er).trans
          (Finset.single_le_sum (fun i hi ↦ Finset.sum_nonneg (hnn i hi)) hp₁)
        have hC2 : (2 : ℝ) ≤ C.card := by exact_mod_cast hC_card
        have hcoef : (1 : ℝ) / N ≤ (C.card : ℝ) / (2 * N) := by
          rw [div_le_div_iff₀ S.N_pos (mul_pos two_pos S.N_pos)]; nlinarith
        exact ((mul_le_mul_of_nonneg_right hcoef (mul_nonneg (half_pos S.hmr).le
          (Real.rpow_pos_of_pos hDC_pos _).le)).trans (mul_le_mul_of_nonneg_left hpsum
          (div_nonneg (Nat.cast_nonneg _) (mul_pos two_pos S.N_pos).le))).trans_eq' (by ring)
      have hexp_all : (∑ i ∈ C, ∑ b ∈ C, ⟪X s i - X s b, swarmPosDeriv S (X s) (Θ s) i⟫) =
          (∑ i ∈ C, ∑ b ∈ C, ⟪X s i - X s b, f_ext i⟫) + ((1 : ℝ) / N) * ∑ i ∈ C, ∑ b ∈ C,
            ⟪X s i - X s b, ∑ j ∈ C.erase i, K i j • (X s j - X s i)⟫ := by
        rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [hsplit i hi, inner_add_right, inner_smul_right]]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hp : D_C ^ (S.β - 1) ≤ S.mr / (2 * N * M_ext) := by
        have h1 := Real.rpow_le_rpow hDC_pos.le
          ((hDC_eq.symm ▸ h_int_all s hs_cc p₁ hp₁ p₂ hp₂).trans hδ_rc) S.β_sub_one_pos.le
        rwa [← Real.rpow_mul (div_pos S.hmr (mul_pos (mul_pos two_pos S.N_pos) hM_ext)).le,
          one_div_mul_cancel S.β_sub_one_pos.ne', Real.rpow_one] at h1
      have hdom : M_ext * D_C ≤ (S.mr / (2 * N)) * D_C ^ (2 - S.β) := by
        have h2N : 0 < 2 * (N : ℝ) * M_ext := mul_pos (mul_pos two_pos S.N_pos) hM_ext
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp h2N.le)
          (Real.rpow_pos_of_pos hDC_pos (2 - S.β)).le
        rw [mul_assoc, ← Real.rpow_add hDC_pos, show S.β - 1 + (2 - S.β) = 1 by ring,
          Real.rpow_one, show 2 * (N : ℝ) * M_ext * (S.mr / (2 * (N : ℝ) * M_ext)) *
            D_C ^ (2 - S.β) = S.mr * D_C ^ (2 - S.β) by
            field_simp [S.N_pos.ne', hM_ext.ne']] at hmul
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos S.N_pos)]; linarith
      rw [hexp_all]; linarith
  have hle_Φ := hΦ_mono ⟨le_rfl, hta1.le⟩ ⟨hta1.le, le_rfl⟩ hta1.le
  have hlb : (1 / 4 : ℝ) * δ_star ^ 2 ≤ clusterVar C (X t_a) := by
    dsimp [clusterVar]; have h0 : δ_star ^ 2 ≤ ‖X t_a i₀ - X t_a j₀‖ ^ 2 := by rw [h_att]
    have hs1 := (h0.trans (Finset.single_le_sum (f := fun b ↦ ‖X t_a i₀ - X t_a b‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hj₀)).trans (Finset.single_le_sum
      (f := fun i ↦ ∑ b ∈ C, ‖X t_a i - X t_a b‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hi₀)
    linarith
  have hub : clusterVar C (X t₁) < (1 / 16 : ℝ) * δ_star ^ 2 := by
    dsimp [clusterVar]; have hN_pos := S.N_pos; have h2N_pos := mul_pos two_pos hN_pos
    have hcard_C : (C.card : ℝ) ≤ N := by
      exact_mod_cast C.card_le_univ.trans_eq (Fintype.card_fin N)
    have hsum_lt : ∑ i ∈ C, ∑ b ∈ C, ‖X t₁ i - X t₁ b‖ ^ 2 <
        (N : ℝ) ^ 2 * (δ_star / (2 * N)) ^ 2 :=
      (Finset.sum_lt_sum_of_nonempty ⟨i₀, hi₀⟩ fun i hi ↦ Finset.sum_lt_sum_of_nonempty ⟨i₀, hi₀⟩
        fun b hb ↦ sq_lt_sq' (by linarith [norm_nonneg (X t₁ i - X t₁ b), div_pos hδ_pos h2N_pos])
          (h_t1_lt i hi b hb)).trans_le <| by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact (by ring : (C.card : ℝ) * ((C.card : ℝ) * (δ_star / (2 * N)) ^ 2) =
          (C.card : ℝ) ^ 2 * (δ_star / (2 * N)) ^ 2).le.trans (mul_le_mul_of_nonneg_right
            (by nlinarith [Nat.cast_nonneg (α := ℝ) C.card]) (sq_nonneg _))
    rw [show (N : ℝ) ^ 2 * (δ_star / (2 * N)) ^ 2 = δ_star ^ 2 / 4 by
      field_simp [hN_pos.ne']; ring] at hsum_lt; linarith
  nlinarith [sq_pos_of_pos hδ_pos]

lemma exists_last_crossing (g : ℝ → ℝ) (δ_star : ℝ) {T t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T)
    (hg_cont : ContinuousOn g (Icc 0 T)) (h0 : δ_star ≤ g 0) (ht1 : g t₁ < δ_star) :
    ∃ t_a ∈ Ico 0 t₁, g t_a = δ_star ∧ ∀ s ∈ Icc t_a t₁, g s ≤ δ_star := by
  let A : Set ℝ := {t ∈ Icc 0 t₁ | δ_star ≤ g t}
  have hA_bdd : BddAbove A := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let t_a := sSup A; have hta_mem : t_a ∈ A :=
    ((hg_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csSup_mem ⟨0, ⟨le_rfl, ht₁.1⟩, h0⟩ hA_bdd
  have hta_lt : t_a < t₁ := lt_of_le_of_ne hta_mem.1.2 fun heq ↦ by
    have h := hta_mem.2; rw [heq] at h; linarith
  have hlt_on : ∀ s ∈ Ioc t_a t₁, g s < δ_star := fun s hs ↦ by_contra fun hge ↦
    hs.1.not_ge (le_csSup hA_bdd ⟨⟨hta_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.1 hge⟩)
  have hta_eq : g t_a = δ_star := by
    refine le_antisymm ?_ hta_mem.2
    have hsub : Icc 0 T ∈ 𝓝[>] t_a := mem_of_superset (Ioo_mem_nhdsGT hta_lt) fun s hs ↦
      ⟨hta_mem.1.1.trans hs.1.le, hs.2.le.trans ht₁.2⟩
    refine le_of_tendsto ((hg_cont t_a ⟨hta_mem.1.1, hta_lt.le.trans ht₁.2⟩).mono_of_mem_nhdsWithin
      hsub) ?_
    filter_upwards [Ioo_mem_nhdsGT hta_lt] with s hs using (hlt_on s ⟨hs.1, hs.2.le⟩).le
  exact ⟨t_a, ⟨hta_mem.1.1, hta_lt⟩, hta_eq, fun s hs ↦
    (eq_or_lt_of_le hs.1).elim (· ▸ hta_eq.le) (fun h ↦ (hlt_on s ⟨h, hs.2⟩).le)⟩

lemma exists_closed_cluster {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {δ_star δ_prev : ℝ} (h_sep : 2 * δ_star < δ_prev)
    (h_gap : ∀ u v : Fin N, u ≠ v → ‖x u - x v‖ ≤ δ_star ∨ δ_prev ≤ ‖x u - x v‖)
    {i₀ j₀ : Fin N} (h_eq : ‖x i₀ - x j₀‖ = δ_star) :
    ∃ C : Finset (Fin N), i₀ ∈ C ∧ j₀ ∈ C ∧
      (∀ a ∈ C, ∀ b ∈ C, ‖x a - x b‖ ≤ δ_star) ∧ (∀ a ∈ C, ∀ c ∉ C, δ_prev ≤ ‖x a - x c‖) := by
  have hδ_nn : 0 ≤ δ_star := h_eq ▸ norm_nonneg _
  let C := Finset.univ.filter fun b ↦ ‖x i₀ - x b‖ ≤ δ_star
  refine ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h_eq.le⟩, fun a ha b hb ↦ ?_, fun a ha c hc ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; simpa
    · have ha' := (Finset.mem_filter.1 ha).2; have hb' := (Finset.mem_filter.1 hb).2
      have htri := norm_sub_rev (x a) (x i₀) ▸ norm_sub_le_norm_sub_add_norm_sub (x a) (x i₀) (x b)
      exact (h_gap a b hab).resolve_right (by linarith)
  · have ha' := (Finset.mem_filter.1 ha).2
    have hc' : ¬ ‖x i₀ - x c‖ ≤ δ_star := fun h ↦ hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hi₀c : i₀ ≠ c := fun h ↦ hc' (by subst h; simpa)
    have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
    have hge_c := (h_gap i₀ c hi₀c).resolve_left hc'
    have htri := norm_sub_le_norm_sub_add_norm_sub (x i₀) (x a) (x c)
    exact (h_gap a c hac).resolve_left fun hle ↦ by linarith

lemma stay_of_gap {φ : ℝ → ℝ} {t_a t₁ δ_star δ_prev : ℝ} (h_lt : δ_star < δ_prev)
    (hφ : ContinuousOn φ (Icc t_a t₁)) (hgap : ∀ s ∈ Icc t_a t₁, φ s ≤ δ_star ∨ δ_prev ≤ φ s) :
    (φ t_a ≤ δ_star → ∀ s ∈ Icc t_a t₁, φ s ≤ δ_star) ∧
      (δ_prev ≤ φ t_a → ∀ s ∈ Icc t_a t₁, δ_prev ≤ φ s) := by
  refine ⟨fun h0 s hs ↦ by_contra fun hgt ↦ ?_, fun h0 s hs ↦ by_contra fun hlt ↦ ?_⟩
  · have hge := (hgap s hs).resolve_left hgt
    obtain ⟨u, hu, _⟩ := intermediate_value_Icc hs.1 (hφ.mono (Icc_subset_Icc_right hs.2))
      ⟨h0.trans (by linarith), (by linarith : (δ_star + δ_prev) / 2 ≤ δ_prev).trans hge⟩
    rcases hgap u ⟨hu.1, hu.2.trans hs.2⟩ with h1 | h2 <;> linarith
  · have hle := (hgap s hs).resolve_right hlt
    obtain ⟨u, hu, _⟩ := intermediate_value_Icc' hs.1 (hφ.mono (Icc_subset_Icc_right hs.2))
      ⟨hle.trans (by linarith), (by linarith : (δ_star + δ_prev) / 2 ≤ δ_prev).trans h0⟩
    rcases hgap u ⟨hu.1, hu.2.trans hs.2⟩ with h1 | h2 <;> linarith

lemma sup_le_of_deriv_nonpos_Icc {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f f' : ι → ℝ → ℝ} {a b B : ℝ} (_hab : a ≤ b)
    (hf_cont : ∀ α ∈ S, ContinuousOn (f α) (Icc a b))
    (hB0 : S.sup' hS (fun α ↦ f α a) ≤ B)
    (hf_deriv : ∀ s ∈ Ioc a b, ∀ α ∈ S, f α s = S.sup' hS (fun β ↦ f β s) → B < f α s →
      HasDerivAt (f α) (f' α s) s ∧ f' α s ≤ 0) :
    ∀ t ∈ Icc a b, S.sup' hS (fun α ↦ f α t) ≤ B := by
  let G : ℝ → ℝ := fun s ↦ S.sup' hS (fun α ↦ f α s)
  have hG_cont : ContinuousOn G (Icc a b) := by
    classical
    clear hB0 hf_deriv
    induction hS using Finset.Nonempty.cons_induction with
    | singleton x => simpa [G, Finset.sup'_singleton] using hf_cont x (Finset.mem_singleton_self x)
    | cons x T hx hT ih =>
      have hfn : (fun s ↦ (Finset.cons x T hx).sup' (Finset.cons_nonempty hx) (fun α ↦ f α s)) =
          fun s ↦ max (f x s) (T.sup' hT (fun α ↦ f α s)) :=
        funext fun s ↦ Finset.sup'_cons (H := hT) (f := fun α ↦ f α s)
      dsimp [G]; rw [hfn]
      exact (hf_cont x (Finset.mem_cons_self x T)).sup
        (ih fun α hα ↦ hf_cont α (Finset.mem_cons_of_mem hα))
  intro t₀ ht₀; by_contra hgt₀
  have hGt₀ : B < G t₀ := not_le.mp hgt₀
  have hta_lt : a < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by subst h0; linarith
  let η : ℝ := (G t₀ - B) / (2 * (t₀ - a))
  have hη : 0 < η := div_pos (sub_pos.mpr hGt₀) (mul_pos two_pos (sub_pos.mpr hta_lt))
  let g : ℝ → ℝ := fun s ↦ G s - η * (s - a)
  obtain ⟨s_star, hs_icc, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hta_lt.le⟩
    ((hG_cont.mono (Icc_subset_Icc_right ht₀.2)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hgt₀_gt : B < g t₀ := by
    dsimp [g, η]; have hne : t₀ - a ≠ 0 := (sub_pos.mpr hta_lt).ne'
    linarith [show G t₀ - (G t₀ - B) / (2 * (t₀ - a)) * (t₀ - a) = (G t₀ + B) / 2 by
      field_simp [hne]; ring]
  have hgs_gt : B < g s_star := hgt₀_gt.trans_le (hs_max ⟨hta_lt.le, le_rfl⟩)
  have hs_gt : a < s_star := lt_of_le_of_ne hs_icc.1 fun h0 ↦ by
    have hg0 : g a ≤ B := by dsimp [g, G]; simpa using hB0
    rw [← h0] at hgs_gt; linarith
  have hGs_gt : B < G s_star := by
    dsimp [g] at hgs_gt; linarith [mul_nonneg hη.le (sub_nonneg.mpr hs_icc.1)]
  obtain ⟨α, hα, hf_eq⟩ := Finset.exists_mem_eq_sup' hS (fun β ↦ f β s_star)
  obtain ⟨hd_α, hf'_np⟩ := hf_deriv s_star ⟨hs_gt, hs_icc.2.trans ht₀.2⟩ α hα hf_eq.symm
    (hf_eq ▸ hGs_gt)
  let h : ℝ → ℝ := fun s ↦ f α s - η * (s - a)
  have hd_h : HasDerivAt h (f' α s_star - η) s_star :=
    (hd_α.sub (((hasDerivAt_id s_star).sub_const a).const_mul η)).congr_deriv (by ring)
  have hev_neg : ∀ᶠ s in 𝓝[<] s_star, slope h s_star s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hd_h).mono_left
      (nhdsWithin_mono s_star fun _ (hs : _ ∈ Iio s_star) ↦ ne_of_lt hs)).eventually
      (Iio_mem_nhds (by linarith))
  have hev_nn : ∀ᶠ s in 𝓝[<] s_star, 0 ≤ slope h s_star s := by
    filter_upwards [Ioo_mem_nhdsLT hs_gt] with s hs
    have hle : h s ≤ h s_star := by
      calc f α s - η * (s - a) ≤ G s - η * (s - a) :=
            sub_le_sub_right (Finset.le_sup' (fun β ↦ f β s) hα) _
        _ ≤ g s_star := hs_max ⟨hs.1.le, hs.2.le.trans hs_icc.2⟩
        _ = h s_star := by dsimp [g, G, h]; rw [hf_eq]
    rw [slope_def_field]; exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hs.2.le)
  obtain ⟨s₁, hlt, hge⟩ := ((hev_neg.and hev_nn).and (Ioo_mem_nhdsLT hs_gt)).exists
  linarith [hlt.1, hlt.2]

end Papers.arxiv_2110_15539
