module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs

/-!
# Reverse Norm Cuts, Global Lipschitz Minimization, and Augmented Lagrangian Cuts

- Formalization of $\ell_1$ ball volume scaling, packing bounds, global minimization by reverse norm
  cuts, convergence and iteration complexity estimates, and augmented Lagrangian (AL) cut duality
  and validity from Kaizhao Sun, Mou Sun, and Wotao Yin, "Decomposition Methods for Global Solutions
  of Mixed-Integer Linear Programs" (`arXiv:2102.11980`, 2021-02-23).

## Main declarations

- **$\ell_1$ volume & packing**: `volume_closedL1Ball`, `card_le_of_pairwise_l1_dist_gt`.
- **Reverse norm cut algorithm**: `IsReverseNormCutSeq`, `isReverseNormCutSeq_iff`,
  `IsReverseNormCutSeq.mem_Z`, `exists_isReverseNormCutSeq`, `IsReverseNormCutSeq.zBest_mem_Z`,
  `IsReverseNormCutSeq.zBest_obj_eq_ub`, `IsReverseNormCutSeq.ub_le_obj`,
  `IsReverseNormCutSeq.ub_antitone`, `IsReverseNormCutSeq.lowerApprox_le_obj_optVal`,
  `IsReverseNormCutSeq.lower_bound_monotone`, `IsReverseNormCutSeq.optVal_le_ub`.
- **Convergence & complexity**: `reverseNormCut_local_gap`, `reverseNormCut_incumbent_eps_opt`,
  `reverseNormCut_pos_terminates`, `reverseNormCut_zero_dichotomy`, `reverseNormCut_complexity`.
- **Augmented Lagrangian cuts**: `zero_pair_mem_dualConstraintSet`,
  `TwoBlockMILP.alRelaxFun_le_penaltyValueFun`, `TwoBlockMILP.alRelaxFun_zero_eq_penaltyValueFun`,
  `TwoBlockMILP.penaltyValueFun_eq_sSup_alRelaxFun`, `TwoBlockMILP.alCut_le_alRelaxFun`,
  `TwoBlockMILP.alCut_le_penaltyValueFun`, `TwoBlockMILP.alCut_self`,
  `TwoBlockMILP.alCut_tight_iff`.

## Source correspondence

- `S2_Literature.tex`: `\label{alg: lip minimization}`, `\label{eq: lip minimization}`,
  `\label{eq: weak duality}`, `\label{eq: strong duality}`, `\label{eq: generalized cut}`,
  `\label{thm: compexlity of lip minimization}`.
- `S7_Appendix.tex` (Appendix A.1): `\label{lemma: local_opt}` (Lemma A.1),
  `\label{sec: proof of lip minimization complexity}`.

## Formalization notes

- In `S2_Literature.tex`, the reverse norm cut procedure (`\label{alg: lip minimization}`) and the
  positive-tolerance clause of its convergence theorem return the current iterate `z^k` when
  `UB - f(z^k) - t^k ≤ ε` (written `f(x^k)` in the source), which need not be `ε`-optimal because
  `UB` may have been attained at an earlier iterate `z^j` (`j < k`). Here `IsReverseNormCutSeq`
  tracks the incumbent `zBest k ∈ Z` attaining `UB`, and `reverseNormCut_incumbent_eps_opt`
  establishes `ε`-optimality of `zBest k` under `UB - (f(z^k) + t^k) ≤ ε` as well as
  `ε`-optimality of both `z^k` and `zBest^k` under the alternative criterion `Q(z^k) - t^k ≤ ε`.
  Minor notation typos (`f(x^k)`/`Q(x^k)` for `f(z^k)`/`Q(z^k)`, `z_k` for `z^k`, and `g^\top x`
  for `g^\top z`) are also normalized.
-/

@[expose] public section

namespace Papers.arxiv_2102_11980

open Optimization

/-! ### 1. L1 Ball Volume Scaling and Packing Bound -/

section VolumeAndPacking

open MeasureTheory
open scoped Pointwise

/-- Lebesgue volume of a closed $\ell_1$ ball scales as `R ^ d` times the volume of the
$\ell_1$ unit ball `TauCeti.l1Ball (Fin d)`, for all dimensions `d` and radii `R ≥ 0`. -/
theorem volume_closedL1Ball {d : ℕ} (c : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedL1Ball c R) = ENNReal.ofReal (R ^ d) * volume (TauCeti.l1Ball (Fin d)) := by
  have himg : closedL1Ball c R = (fun y ↦ c + y) '' (R • TauCeti.l1Ball (Fin d)) := by
    rw [closedL1Ball_eq_vadd_smul_l1Ball hR, ← Set.image_smul, Set.image_image]
  have hpre : ((fun y ↦ c + y) '' (R • TauCeti.l1Ball (Fin d))) =
      ((-c + ·) ⁻¹' (R • TauCeti.l1Ball (Fin d))) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hwy⟩ ↦ by simpa [← hwy] using hw,
      fun hy ↦ ⟨-c + y, hy, add_neg_cancel_left c y⟩⟩
  rw [himg, hpre, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hR,
    Module.finrank_fin_fun]

/-- Packing bound in `Fin d → ℝ`: any `T` points inside a closed $\ell_1$ ball of radius `R` whose
pairwise $\ell_1$ distances strictly exceed `eps / L` satisfy
`(T : ℝ) ≤ (1 + 2 * L * R / eps) ^ d`, including `d = 0`, `R = 0`, and `T ≤ 1`. -/
theorem card_le_of_pairwise_l1_dist_gt {d : ℕ} {Z : Set (Fin d → ℝ)} {zBar : Fin d → ℝ}
    {R eps L : ℝ} (hR : 0 ≤ R) (hsub : Z ⊆ closedL1Ball zBar R) (heps : 0 < eps)
    (hL : 0 < L) {T : ℕ} {z : ℕ → Fin d → ℝ} (hz_mem : ∀ i < T, z i ∈ Z)
    (hsep : ∀ i < T, ∀ j < T, i ≠ j → eps / L < l1Norm (z i - z j)) :
    (T : ℝ) ≤ (1 + 2 * L * R / eps) ^ d := by
  let r : ℝ := eps / (2 * L)
  have hr : 0 < r := div_pos heps (mul_pos zero_lt_two hL)
  have hdisj : Set.Pairwise (Finset.range T : Set ℕ) fun i j ↦
      Disjoint (closedL1Ball (z i) r) (closedL1Ball (z j) r) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    rw [mem_closedL1Ball_iff] at hyi hyj
    have htri : l1Norm (z i - z j) ≤ l1Norm (y - z i) + l1Norm (y - z j) := by
      have hsplit : z i - z j = -(y - z i) + (y - z j) := by abel
      rw [hsplit]
      exact (l1Norm_add_le _ _).trans_eq (by rw [l1Norm_neg])
    have hle : l1Norm (z i - z j) ≤ eps / L := by
      calc l1Norm (z i - z j) ≤ r + r := htri.trans (add_le_add hyi hyj)
        _ = eps / L := by dsimp only [r]; field_simp [hL.ne']; ring
    exact not_lt.mpr hle (hsep i hi j hj hij)
  have hUsub : (⋃ i ∈ Finset.range T, closedL1Ball (z i) r) ⊆ closedL1Ball zBar (R + r) := by
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hy
    rcases hy with ⟨i, hi, hyi⟩
    rw [mem_closedL1Ball_iff] at hyi ⊢
    have hzi : l1Norm (z i - zBar) ≤ R := (mem_closedL1Ball_iff).mp (hsub (hz_mem i hi))
    have hsplit : y - zBar = (y - z i) + (z i - zBar) := by abel
    rw [hsplit]
    exact (l1Norm_add_le _ _).trans (by linarith)
  have hmeas : ∀ i ∈ Finset.range T, MeasurableSet (closedL1Ball (z i) r) :=
    fun i _ ↦ (isClosed_closedL1Ball (z i) r).measurableSet
  have hvol_le : (T : ENNReal) * (ENNReal.ofReal (r ^ d) * volume (TauCeti.l1Ball (Fin d))) ≤
      ENNReal.ofReal ((R + r) ^ d) * volume (TauCeti.l1Ball (Fin d)) := by
    calc (T : ENNReal) * (ENNReal.ofReal (r ^ d) * volume (TauCeti.l1Ball (Fin d)))
        = ∑ i ∈ Finset.range T, volume (closedL1Ball (z i) r) := by
          simp_rw [volume_closedL1Ball _ hr.le, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = volume (⋃ i ∈ Finset.range T, closedL1Ball (z i) r) :=
          (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ volume (closedL1Ball zBar (R + r)) := measure_mono hUsub
      _ = ENNReal.ofReal ((R + r) ^ d) * volume (TauCeti.l1Ball (Fin d)) :=
          volume_closedL1Ball zBar (add_nonneg hR hr.le)
  have hball_pos : 0 < volume (TauCeti.l1Ball (Fin d)) := by
    rw [TauCeti.volume_l1Ball (Fin d), ENNReal.ofReal_pos]
    positivity
  have hball_lt_top : volume (TauCeti.l1Ball (Fin d)) < ⊤ := by
    rw [TauCeti.volume_l1Ball (Fin d)]
    exact ENNReal.ofReal_lt_top
  have hpow_le : (T : ENNReal) * ENNReal.ofReal (r ^ d) ≤ ENNReal.ofReal ((R + r) ^ d) := by
    rw [← mul_assoc] at hvol_le
    exact (ENNReal.mul_le_mul_iff_left hball_pos.ne' hball_lt_top.ne).mp hvol_le
  have hreal_le : (T : ℝ) * r ^ d ≤ (R + r) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)] at hpow_le
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (add_nonneg hR hr.le) d)).mp hpow_le
  have hrpow : 0 < r ^ d := pow_pos hr d
  calc (T : ℝ) ≤ (R + r) ^ d / r ^ d := (le_div_iff₀ hrpow).mpr hreal_le
    _ = ((R + r) / r) ^ d := (div_pow (R + r) r d).symm
    _ = (1 + 2 * L * R / eps) ^ d := by
      congr 1; dsimp only [r]; field_simp [heps.ne', hL.ne']; ring

end VolumeAndPacking

/-! ### 2. Global Lipschitz Minimization by Reverse Norm Cuts -/

section ReverseNormCutAlgorithm

/-- Predicate characterizing an infinite trajectory `(z, t, ub, zBest)` generated by the reverse
norm cut minimization procedure (global minimization of `f + Q` over `Z` via `lowerApprox Q K`),
together with the tracked best-upper-bound incumbent sequence `zBest`. -/
structure IsReverseNormCutSeq {d : ℕ} (Z : Set (Fin d → ℝ)) (f Q : (Fin d → ℝ) → ℝ)
    (K : ℝ) (z : ℕ → Fin d → ℝ) (t ub : ℕ → ℝ) (zBest : ℕ → Fin d → ℝ) : Prop where
  /-- Initial point `z 0` lies in `Z`. -/
  z0_mem : z 0 ∈ Z
  /-- At each step `k ≥ 1`, `z k ∈ Z` minimizes `f + lowerApprox Q K {z 0, ..., z (k - 1)}`. -/
  step : ∀ k ≥ 1, z k ∈ Z ∧
    ∀ y ∈ Z, f (z k) + lowerApprox Q K (Finset.image z (Finset.range k)) (z k) ≤
      f y + lowerApprox Q K (Finset.image z (Finset.range k)) y
  /-- Lower bound `t k` records the cutting-plane value at `z k` for `k ≥ 1`. -/
  t_eq : ∀ k ≥ 1, t k = lowerApprox Q K (Finset.image z (Finset.range k)) (z k)
  /-- Upper bound initialization `ub 1 = f (z 1) + Q (z 1)`. -/
  ub_one : ub 1 = f (z 1) + Q (z 1)
  /-- Upper bound recurrence `ub (k + 1) = min (ub k) (f (z (k + 1)) + Q (z (k + 1)))`. -/
  ub_succ : ∀ k ≥ 1, ub (k + 1) = min (ub k) (f (z (k + 1)) + Q (z (k + 1)))
  /-- Incumbent initialization `zBest 1 = z 1`. -/
  zBest_one : zBest 1 = z 1
  /-- Incumbent recurrence updating `zBest (k + 1)` whenever `ub` strictly or weakly improves. -/
  zBest_succ : ∀ k ≥ 1,
    zBest (k + 1) = if f (z (k + 1)) + Q (z (k + 1)) ≤ ub k then z (k + 1) else zBest k

/-- Equivalence characterization of `IsReverseNormCutSeq`. -/
@[simp, grind =] lemma isReverseNormCutSeq_iff {d : ℕ} {Z : Set (Fin d → ℝ)}
    {f Q : (Fin d → ℝ) → ℝ} {K : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ}
    {zBest : ℕ → Fin d → ℝ} :
    IsReverseNormCutSeq Z f Q K z t ub zBest ↔
      z 0 ∈ Z ∧
      (∀ k ≥ 1, z k ∈ Z ∧
        ∀ y ∈ Z, f (z k) + lowerApprox Q K (Finset.image z (Finset.range k)) (z k) ≤
          f y + lowerApprox Q K (Finset.image z (Finset.range k)) y) ∧
      (∀ k ≥ 1, t k = lowerApprox Q K (Finset.image z (Finset.range k)) (z k)) ∧
      ub 1 = f (z 1) + Q (z 1) ∧
      (∀ k ≥ 1, ub (k + 1) = min (ub k) (f (z (k + 1)) + Q (z (k + 1)))) ∧
      zBest 1 = z 1 ∧
      (∀ k ≥ 1,
        zBest (k + 1) = if f (z (k + 1)) + Q (z (k + 1)) ≤ ub k then z (k + 1) else zBest k) :=
  ⟨fun h ↦ ⟨h.z0_mem, h.step, h.t_eq, h.ub_one, h.ub_succ, h.zBest_one, h.zBest_succ⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

private noncomputable def rncPickMin {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    (hZne : Z.Nonempty) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (Q : (Fin d → ℝ) → ℝ) (K : ℝ)
    (ZBar : Finset (Fin d → ℝ)) : Fin d → ℝ :=
  Classical.choose
    (hZc.exists_isMinOn hZne (hf.add (continuous_lowerApprox Q K ZBar)).continuousOn)

private lemma rncPickMin_spec {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    (hZne : Z.Nonempty) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (Q : (Fin d → ℝ) → ℝ) (K : ℝ)
    (ZBar : Finset (Fin d → ℝ)) :
    rncPickMin hZc hZne hf Q K ZBar ∈ Z ∧
      ∀ y ∈ Z, f (rncPickMin hZc hZne hf Q K ZBar) +
          lowerApprox Q K ZBar (rncPickMin hZc hZne hf Q K ZBar) ≤
        f y + lowerApprox Q K ZBar y :=
  Classical.choose_spec
    (hZc.exists_isMinOn hZne (hf.add (continuous_lowerApprox Q K ZBar)).continuousOn)

private noncomputable def rncState {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    (z0 : Fin d → ℝ) (hz0 : z0 ∈ Z) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (Q : (Fin d → ℝ) → ℝ) (K : ℝ) : ℕ → (Fin d → ℝ) × Finset (Fin d → ℝ)
  | 0 => (z0, {z0})
  | k + 1 =>
    let prev := rncState hZc z0 hz0 hf Q K k
    let w := rncPickMin hZc ⟨z0, hz0⟩ hf Q K prev.2
    (w, insert w prev.2)

private lemma rncState_snd_eq {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    (z0 : Fin d → ℝ) (hz0 : z0 ∈ Z) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (Q : (Fin d → ℝ) → ℝ) (K : ℝ) (k : ℕ) :
    (rncState hZc z0 hz0 hf Q K k).2 =
      Finset.image (fun i ↦ (rncState hZc z0 hz0 hf Q K i).1) (Finset.range (k + 1)) := by
  induction k with
  | zero => simp [rncState]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    rfl

private noncomputable def rncUbSeq {d : ℕ} (f Q : (Fin d → ℝ) → ℝ) (z : ℕ → Fin d → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => f (z 1) + Q (z 1)
  | k + 2 => min (rncUbSeq f Q z (k + 1)) (f (z (k + 2)) + Q (z (k + 2)))

private noncomputable def rncZBestSeq {d : ℕ} (f Q : (Fin d → ℝ) → ℝ) (z : ℕ → Fin d → ℝ) :
    ℕ → Fin d → ℝ
  | 0 => z 0
  | 1 => z 1
  | k + 2 =>
    if f (z (k + 2)) + Q (z (k + 2)) ≤ rncUbSeq f Q z (k + 1) then z (k + 2)
    else rncZBestSeq f Q z (k + 1)

/-- Existence of a valid `IsReverseNormCutSeq` trajectory starting from `z0 ∈ Z` whenever `Z` is
compact and `f` is continuous (for arbitrary `Q` and `K`, since `lowerApprox Q K` is always
continuous). -/
theorem exists_isReverseNormCutSeq {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    {z0 : Fin d → ℝ} (hz0 : z0 ∈ Z) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (Q : (Fin d → ℝ) → ℝ) (K : ℝ) :
    ∃ z t ub zBest, z 0 = z0 ∧ IsReverseNormCutSeq Z f Q K z t ub zBest := by
  let z : ℕ → Fin d → ℝ := fun k ↦ (rncState hZc z0 hz0 hf Q K k).1
  let t : ℕ → ℝ := fun k ↦ lowerApprox Q K (Finset.image z (Finset.range k)) (z k)
  let ub : ℕ → ℝ := rncUbSeq f Q z
  let zBest : ℕ → Fin d → ℝ := rncZBestSeq f Q z
  refine ⟨z, t, ub, zBest, rfl, ?_⟩
  refine ⟨hz0, ?_, fun k _ ↦ rfl, rfl, ?_, rfl, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hS : (rncState hZc z0 hz0 hf Q K m).2 = Finset.image z (Finset.range (m + 1)) :=
      rncState_snd_eq hZc z0 hz0 hf Q K m
    simpa [z, rncState, hS] using
      rncPickMin_spec hZc ⟨z0, hz0⟩ hf Q K (rncState hZc z0 hz0 hf Q K m).2
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl

namespace IsReverseNormCutSeq
variable {d : ℕ} {Z : Set (Fin d → ℝ)} {f Q : (Fin d → ℝ) → ℝ} {K : ℝ}
  {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}

/-- Every iterate `z k` (`k : ℕ`) belongs to `Z`. -/
theorem mem_Z (h : IsReverseNormCutSeq Z f Q K z t ub zBest) (k : ℕ) : z k ∈ Z := by
  rcases k with _ | k
  · exact h.z0_mem
  · exact (h.step (k + 1) (by omega)).1

/-- Every incumbent `zBest k` (`k ≥ 1`) belongs to `Z`. -/
theorem zBest_mem_Z (h : IsReverseNormCutSeq Z f Q K z t ub zBest) {k : ℕ} (hk : 1 ≤ k) :
    zBest k ∈ Z := by
  induction k, hk using Nat.le_induction with
  | base => rw [h.zBest_one]; exact h.mem_Z 1
  | succ k hk ih =>
    rw [h.zBest_succ k hk]
    split_ifs
    · exact h.mem_Z (k + 1)
    · exact ih

/-- The incumbent `zBest k` (`k ≥ 1`) attains the upper bound `ub k`. -/
theorem zBest_obj_eq_ub (h : IsReverseNormCutSeq Z f Q K z t ub zBest) {k : ℕ} (hk : 1 ≤ k) :
    f (zBest k) + Q (zBest k) = ub k := by
  induction k, hk using Nat.le_induction with
  | base => rw [h.zBest_one, h.ub_one]
  | succ k hk ih =>
    rw [h.zBest_succ k hk, h.ub_succ k hk]
    split_ifs with hle
    · exact (min_eq_right hle).symm
    · exact ih.trans (min_eq_left (le_of_not_ge hle)).symm

/-- For `1 ≤ j ≤ k`, `ub k ≤ f (z j) + Q (z j)`. -/
theorem ub_le_obj (h : IsReverseNormCutSeq Z f Q K z t ub zBest) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : ub k ≤ f (z j) + Q (z j) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    cases m with
    | zero => rw [h.ub_one]
    | succ m => rw [h.ub_succ (m + 1) (by omega)]; exact min_le_right _ _
  | succ k hjk ih =>
    rw [h.ub_succ k (hj.trans hjk)]
    exact (min_le_left _ _).trans ih

/-- The upper bound sequence `ub` is nonincreasing on `ℕ_{\ge 1}`. -/
theorem ub_antitone (h : IsReverseNormCutSeq Z f Q K z t ub zBest) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : ub k ≤ ub j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    rw [h.ub_succ k (hj.trans hjk)]
    exact (min_le_left _ _).trans ih

private lemma cut_le_obj_mem (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    {k : ℕ} (hk : 1 ≤ k) {y : Fin d → ℝ} (hy : y ∈ Z) :
    f (z k) + t k ≤ f y + Q y := by
  have hZbar_ne : (Finset.image z (Finset.range k)).Nonempty :=
    ⟨z 0, Finset.mem_image_of_mem z (Finset.mem_range.mpr hk)⟩
  have hlow : lowerApprox Q K (Finset.image z (Finset.range k)) y ≤ Q y := by
    refine lowerApprox_le_of_lipschitz Q K hZbar_ne y fun zBar hzBar ↦ ?_
    rcases Finset.mem_image.mp hzBar with ⟨j, _, rfl⟩
    exact hLip y hy (z j) (h.mem_Z j)
  rw [h.t_eq k hk]
  exact ((h.step k hk).2 y hy).trans (add_le_add_right hlow (f y))

private lemma bddBelow_obj_of_lip (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v)) :
    BddBelow ((fun w ↦ f w + Q w) '' Z) :=
  ⟨f (z 1) + t 1, fun _ ⟨w, hw, hweq⟩ ↦
    hweq ▸ h.cut_le_obj_mem hLip le_rfl hw (y := w)⟩

/-- Every cutting-plane lower bound `f (z k) + t k` (`k ≥ 1`) bounds `sInf ((f + Q) '' Z)` from
below when `Q` satisfies the reverse Lipschitz condition on `Z`. -/
theorem lowerApprox_le_obj_optVal (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v)) {k : ℕ} (hk : 1 ≤ k) :
    f (z k) + t k ≤ sInf ((fun w ↦ f w + Q w) '' Z) :=
  le_csInf (Set.Nonempty.image _ ⟨z 0, h.z0_mem⟩) fun _ ⟨w, hw, hweq⟩ ↦
    hweq ▸ h.cut_le_obj_mem hLip hk hw (y := w)

/-- The cutting-plane lower bound sequence `f (z k) + t k` is nondecreasing on `ℕ_{\ge 1}`. -/
theorem lower_bound_monotone (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    {k : ℕ} (hk : 1 ≤ k) : f (z k) + t k ≤ f (z (k + 1)) + t (k + 1) := by
  have hZbar_ne : (Finset.image z (Finset.range k)).Nonempty :=
    ⟨z 0, Finset.mem_image_of_mem z (Finset.mem_range.mpr hk)⟩
  have hsub : Finset.image z (Finset.range k) ⊆ Finset.image z (Finset.range (k + 1)) :=
    Finset.image_subset_image (Finset.range_mono (Nat.le_succ k))
  have hmono : lowerApprox Q K (Finset.image z (Finset.range k)) (z (k + 1)) ≤
      lowerApprox Q K (Finset.image z (Finset.range (k + 1))) (z (k + 1)) :=
    lowerApprox_mono_finset Q K hZbar_ne hsub (z (k + 1))
  rw [h.t_eq k hk, h.t_eq (k + 1) (by omega)]
  exact ((h.step k hk).2 (z (k + 1)) (h.mem_Z (k + 1))).trans (add_le_add_right hmono _)

/-- The optimal value `sInf ((f + Q) '' Z)` is bounded above by `ub k` (`k ≥ 1`) whenever the
objective image is bounded below on `Z`. -/
theorem optVal_le_ub (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hbdd : BddBelow ((fun w ↦ f w + Q w) '' Z)) {k : ℕ} (hk : 1 ≤ k) :
    sInf ((fun w ↦ f w + Q w) '' Z) ≤ ub k :=
  (csInf_le hbdd ⟨zBest k, h.zBest_mem_Z hk, rfl⟩).trans_eq (h.zBest_obj_eq_ub hk)

end IsReverseNormCutSeq

/-! ### 3. Local Cut Gap, Convergence, and Complexity -/

/-- Local cut-approximation gap bound: if `z' ∈ Z` is within `2 * K * l1Norm (z' - z k) ≤ eps` of
iterate `z k`, then the cut approximation after step `k` has gap at most `eps` at `z'`. -/
theorem reverseNormCut_local_gap {d : ℕ} {Z : Set (Fin d → ℝ)} {f Q : (Fin d → ℝ) → ℝ}
    {K : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    (k : ℕ) {z' : Fin d → ℝ} (hz' : z' ∈ Z) {eps : ℝ}
    (hdist : 2 * K * l1Norm (z' - z k) ≤ eps) :
    Q z' - lowerApprox Q K (Finset.image z (Finset.range (k + 1))) z' ≤ eps := by
  have hmem : z k ∈ Finset.image z (Finset.range (k + 1)) :=
    Finset.mem_image_of_mem z (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hrc : Q (z k) - K * l1Norm (z' - z k) ≤
      lowerApprox Q K (Finset.image z (Finset.range (k + 1))) z' := by
    rw [← reverseNormCut_def Q K (z k) z']
    exact reverseNormCut_le_lowerApprox Q K hmem z'
  have hlip_pt : Q z' - Q (z k) ≤ K * l1Norm (z' - z k) :=
    (abs_sub_le_iff.mp (hLip z' hz' (z k) (h.mem_Z k))).1
  linarith

/-- Soundness of termination criteria for the reverse norm cut procedure at any step `k ≥ 1`:
- `ub k - (f (z k) + t k) ≤ eps` guarantees `zBest k ∈ Z` is `eps`-optimal on `Z`;
- `Q (z k) - t k ≤ eps` guarantees `z k ∈ Z` is `eps`-optimal on `Z` and implies
  `ub k - (f (z k) + t k) ≤ eps`. -/
theorem reverseNormCut_incumbent_eps_opt {d : ℕ} {Z : Set (Fin d → ℝ)} {f Q : (Fin d → ℝ) → ℝ}
    {K : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    {k : ℕ} (hk : 1 ≤ k) {eps : ℝ} :
    (ub k - (f (z k) + t k) ≤ eps →
      zBest k ∈ Z ∧ f (zBest k) + Q (zBest k) ≤ sInf ((fun w ↦ f w + Q w) '' Z) + eps) ∧
    (Q (z k) - t k ≤ eps →
      z k ∈ Z ∧ f (z k) + Q (z k) ≤ sInf ((fun w ↦ f w + Q w) '' Z) + eps ∧
        ub k - (f (z k) + t k) ≤ eps) := by
  have hlow : f (z k) + t k ≤ sInf ((fun w ↦ f w + Q w) '' Z) :=
    h.lowerApprox_le_obj_optVal hLip hk
  refine ⟨fun hub ↦ ?_, fun hq ↦ ?_⟩
  · refine ⟨h.zBest_mem_Z hk, ?_⟩
    rw [h.zBest_obj_eq_ub hk]
    linarith
  · have hub_le : ub k ≤ f (z k) + Q (z k) := h.ub_le_obj hk le_rfl
    refine ⟨h.mem_Z k, by linarith, by linarith⟩

private lemma exists_subseq_gap_le {d : ℕ} {Z : Set (Fin d → ℝ)} {f Q : (Fin d → ℝ) → ℝ}
    {K : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest)
    (hZc : IsCompact Z) (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, 1 ≤ φ (j + 1) ∧ Q (z (φ (j + 1))) - t (φ (j + 1)) ≤ δ := by
  obtain ⟨zStar, _, ψ, hψ, hconv⟩ := hZc.tendsto_subseq fun j ↦ h.mem_Z (φ j)
  let η : ℕ → ℕ := φ ∘ ψ
  have hη : StrictMono η := hφ.comp hψ
  have hconv_succ : Filter.Tendsto (fun n ↦ z (η (n + 1))) Filter.atTop (nhds zStar) :=
    hconv.comp (Filter.tendsto_add_atTop_nat 1)
  have hnorm_lim :
      Filter.Tendsto (fun n ↦ 2 * K * l1Norm (z (η (n + 1)) - z (η n))) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n ↦ z (η (n + 1)) - z (η n)) Filter.atTop
        (nhds (zStar - zStar)) := hconv_succ.sub hconv
    rw [sub_self] at hsub
    have hmul := (continuous_l1Norm.continuousAt.tendsto.comp hsub).const_mul (2 * K)
    simpa [l1Norm_zero, mul_zero] using hmul
  have hev : ∀ᶠ n in Filter.atTop, 2 * K * l1Norm (z (η (n + 1)) - z (η n)) ≤ δ :=
    hnorm_lim.eventually (Iic_mem_nhds hδ)
  obtain ⟨n, hn⟩ := hev.exists
  have hlt : η n < η (n + 1) := hη (Nat.lt_succ_self n)
  have hk1 : 1 ≤ η (n + 1) := by omega
  have hsub_fin : Finset.image z (Finset.range (η n + 1)) ⊆
      Finset.image z (Finset.range (η (n + 1))) :=
    Finset.image_subset_image (Finset.range_mono (by omega))
  have hne_fin : (Finset.image z (Finset.range (η n + 1))).Nonempty :=
    ⟨z 0, Finset.mem_image_of_mem z (Finset.mem_range.mpr (Nat.succ_pos _))⟩
  have hmono : lowerApprox Q K (Finset.image z (Finset.range (η n + 1))) (z (η (n + 1))) ≤
      lowerApprox Q K (Finset.image z (Finset.range (η (n + 1)))) (z (η (n + 1))) :=
    lowerApprox_mono_finset Q K hne_fin hsub_fin (z (η (n + 1)))
  have hgap : Q (z (η (n + 1))) - t (η (n + 1)) ≤ δ := by
    rw [h.t_eq (η (n + 1)) hk1]
    exact (sub_le_sub_left hmono _).trans
      (reverseNormCut_local_gap h hLip (η n) (h.mem_Z (η (n + 1))) hn)
  have hle_ind : ψ n + 1 ≤ ψ (n + 1) := hψ (Nat.lt_succ_self n)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hle_ind
  refine ⟨ψ n + m, ?_, ?_⟩
  · have hEq : ψ n + m + 1 = ψ (n + 1) := by omega
    simpa [η, Function.comp, hEq] using hk1
  · have hEq : ψ n + m + 1 = ψ (n + 1) := by omega
    simpa [η, Function.comp, hEq] using hgap

/-- Finite termination at positive tolerance `0 < eps`: when `Z` is compact and `Q` satisfies the
reverse Lipschitz condition on `Z`, the reverse norm cut sequence reaches `Q (z k) - t k ≤ eps`
at some `k ≥ 1`, hence `ub k - (f (z k) + t k) ≤ eps` and both `zBest k` and `z k` are
`eps`-optimal on `Z`. -/
theorem reverseNormCut_pos_terminates {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    {f Q : (Fin d → ℝ) → ℝ} {K : ℝ}
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    {eps : ℝ} (heps : 0 < eps) {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest) :
    ∃ k ≥ 1, Q (z k) - t k ≤ eps ∧ ub k - (f (z k) + t k) ≤ eps ∧
      zBest k ∈ Z ∧ f (zBest k) + Q (zBest k) ≤ sInf ((fun w ↦ f w + Q w) '' Z) + eps ∧
      z k ∈ Z ∧ f (z k) + Q (z k) ≤ sInf ((fun w ↦ f w + Q w) '' Z) + eps := by
  obtain ⟨j, hj1, hjgap⟩ := exists_subseq_gap_le h hZc hLip strictMono_id heps
  have hopt := reverseNormCut_incumbent_eps_opt h hLip hj1 (eps := eps)
  obtain ⟨hzj, hzj_opt, hub_gap⟩ := hopt.2 hjgap
  obtain ⟨hzBest, hzBest_opt⟩ := hopt.1 hub_gap
  exact ⟨j + 1, hj1, hjgap, hub_gap, hzBest, hzBest_opt, hzj, hzj_opt⟩

private lemma gap_tendsto_zero {d : ℕ} {Z : Set (Fin d → ℝ)} {f Q : (Fin d → ℝ) → ℝ}
    {K : ℝ} {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest) (hZc : IsCompact Z)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v)) :
    Filter.Tendsto (fun k ↦ Q (z k) - t k) Filter.atTop (nhds 0) := by
  have hgap_nonneg : ∀ k ≥ 1, 0 ≤ Q (z k) - t k := fun k hk ↦ by
    have hZbar_ne : (Finset.image z (Finset.range k)).Nonempty :=
      ⟨z 0, Finset.mem_image_of_mem z (Finset.mem_range.mpr hk)⟩
    have hlow : lowerApprox Q K (Finset.image z (Finset.range k)) (z k) ≤ Q (z k) := by
      refine lowerApprox_le_of_lipschitz Q K hZbar_ne (z k) fun zBar hzBar ↦ ?_
      rcases Finset.mem_image.mp hzBar with ⟨j, _, rfl⟩
      exact hLip (z k) (h.mem_Z k) (z j) (h.mem_Z j)
    rw [h.t_eq k hk]
    linarith
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq_ge : ∃ᶠ k in Filter.atTop, 1 ≤ k ∧ ε ≤ Q (z k) - t k := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hkd⟩ := hfreq (max N 1)
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hkN
    refine ⟨k, (le_max_left N 1).trans hkN, hk1, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nonneg k hk1)] at hkd
    exact hkd
  obtain ⟨φ, hφ, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq_ge
  obtain ⟨j, _, hjgap⟩ := exists_subseq_gap_le h hZc hLip hφ (half_pos hε)
  have hbad := (hφ_prop (j + 1)).2
  linarith

/-- Dichotomy for reverse norm cut minimization at zero tolerance (`\varepsilon = 0`): either the
upper-lower gap becomes nonpositive in finitely many iterations, giving a global minimizer `zBest k`
on `Z`, or the lower bounds `f (z k) + t k` increase monotonically to `sInf ((f + Q) '' Z)` and
every cluster point of `{z k}` lies in `Z` and minimizes `f + Q` on `Z`. -/
theorem reverseNormCut_zero_dichotomy {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    {f Q : (Fin d → ℝ) → ℝ} (hf : Continuous f) {K : ℝ}
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest) :
    (∃ k ≥ 1, ub k - (f (z k) + t k) ≤ 0 ∧ zBest k ∈ Z ∧
      IsMinOn (fun w ↦ f w + Q w) Z (zBest k)) ∨
    ((∀ k ≥ 1, 0 < ub k - (f (z k) + t k)) ∧
      MonotoneOn (fun k ↦ f (z k) + t k) (Set.Ici 1) ∧
      Filter.Tendsto (fun k ↦ f (z k) + t k) Filter.atTop
        (nhds (sInf ((fun w ↦ f w + Q w) '' Z))) ∧
      ∀ zStar, MapClusterPt zStar Filter.atTop z →
        zStar ∈ Z ∧ IsMinOn (fun w ↦ f w + Q w) Z zStar) := by
  let objVal : ℝ := sInf ((fun w ↦ f w + Q w) '' Z)
  have hbdd : BddBelow ((fun w ↦ f w + Q w) '' Z) := h.bddBelow_obj_of_lip hLip
  by_cases hterm : ∃ k ≥ 1, ub k - (f (z k) + t k) ≤ 0
  · refine Or.inl ?_
    obtain ⟨k, hk, hgap⟩ := hterm
    refine ⟨k, hk, hgap, h.zBest_mem_Z hk, fun y hy ↦ ?_⟩
    change f (zBest k) + Q (zBest k) ≤ f y + Q y
    have hlow : f (z k) + t k ≤ objVal := h.lowerApprox_le_obj_optVal hLip hk
    have hopt_le : objVal ≤ f y + Q y := csInf_le hbdd ⟨y, hy, rfl⟩
    rw [h.zBest_obj_eq_ub hk]
    linarith
  · push Not at hterm
    have hgap_tendsto : Filter.Tendsto (fun k ↦ Q (z k) - t k) Filter.atTop (nhds 0) :=
      gap_tendsto_zero h hZc hLip
    have hobj_tendsto : Filter.Tendsto (fun k ↦ f (z k) + t k) Filter.atTop (nhds objVal) := by
      have hlo : Filter.Tendsto (fun k ↦ objVal - (Q (z k) - t k)) Filter.atTop (nhds objVal) := by
        simpa using tendsto_const_nhds.sub hgap_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hub_le : objVal ≤ ub k := h.optVal_le_ub hbdd hk
        have hobj_le : ub k ≤ f (z k) + Q (z k) := h.ub_le_obj hk le_rfl
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        exact h.lowerApprox_le_obj_optVal hLip hk
    refine Or.inr ⟨hterm, ?_, hobj_tendsto, ?_⟩
    · intro j hj k hk hjk
      have hj1 : 1 ≤ j := hj
      induction k, hjk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hjk ih => exact (ih (hj1.trans hjk)).trans (h.lower_bound_monotone (hj1.trans hjk))
    · intro zStar hzStar
      obtain ⟨ψ, hψ, hconv⟩ := hzStar.tendsto_subseq
      have hzStar_mem : zStar ∈ Z :=
        hZc.isClosed.mem_of_tendsto hconv (Filter.Eventually.of_forall fun j ↦ h.mem_Z (ψ j))
      refine ⟨hzStar_mem, fun y hy ↦ ?_⟩
      change f zStar + Q zStar ≤ f y + Q y
      have hf_lim : Filter.Tendsto (fun j ↦ f (z (ψ j))) Filter.atTop (nhds (f zStar)) :=
        hf.continuousAt.tendsto.comp hconv
      have hQ_lim : Filter.Tendsto (fun j ↦ Q (z (ψ j))) Filter.atTop (nhds (Q zStar)) := by
        have hnorm_lim : Filter.Tendsto (fun j ↦ K * l1Norm (z (ψ j) - zStar)) Filter.atTop
            (nhds 0) := by
          have hsub : Filter.Tendsto (fun j ↦ z (ψ j) - zStar) Filter.atTop
              (nhds (zStar - zStar)) := hconv.sub tendsto_const_nhds
          rw [sub_self] at hsub
          have hmul := (continuous_l1Norm.continuousAt.tendsto.comp hsub).const_mul K
          simpa [l1Norm_zero, mul_zero] using hmul
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub hnorm_lim)
          (by simpa using tendsto_const_nhds.add hnorm_lim)
          (fun j ↦ ?_) (fun j ↦ ?_)
        · have h1 := (abs_sub_le_iff.mp (hLip (z (ψ j)) (h.mem_Z (ψ j)) zStar hzStar_mem)).2
          linarith
        · have h1 := (abs_sub_le_iff.mp (hLip (z (ψ j)) (h.mem_Z (ψ j)) zStar hzStar_mem)).1
          linarith
      have hobj_lim1 : Filter.Tendsto (fun j ↦ f (z (ψ j)) + Q (z (ψ j))) Filter.atTop
          (nhds (f zStar + Q zStar)) := hf_lim.add hQ_lim
      have hobj_lim2 : Filter.Tendsto (fun j ↦ f (z (ψ j)) + Q (z (ψ j))) Filter.atTop
          (nhds objVal) := by
        have hsum := (hobj_tendsto.comp hψ.tendsto_atTop).add (hgap_tendsto.comp hψ.tendsto_atTop)
        simpa [add_assoc, add_sub_cancel] using hsum
      have heq_val : f zStar + Q zStar = objVal := tendsto_nhds_unique hobj_lim1 hobj_lim2
      exact heq_val.trans_le (csInf_le hbdd ⟨y, hy, rfl⟩)

/-- Iteration complexity bound for reverse norm cut minimization: under compactness of `Z`,
`Z ⊆ closedL1Ball zBar R` (`0 ≤ R`), `0 ≤ K`, `K`-Lipschitzness of `Q` on `Z`, and `0 < eps`, there
exists `T ≥ 1` with `(T : ℝ) ≤ (1 + 4 * K * R / eps) ^ d` at which `Q (z T) - t T ≤ eps`,
`ub T - (f (z T) + t T) ≤ eps`, and both `zBest T` and `z T` are `eps`-optimal on `Z`. -/
theorem reverseNormCut_complexity {d : ℕ} {Z : Set (Fin d → ℝ)} (hZc : IsCompact Z)
    {zBar : Fin d → ℝ} {R : ℝ} {f Q : (Fin d → ℝ) → ℝ} {K eps : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ u ∈ Z, ∀ v ∈ Z, |Q u - Q v| ≤ K * l1Norm (u - v))
    (heps : 0 < eps) (hR : 0 ≤ R) (hsub : Z ⊆ closedL1Ball zBar R)
    {z : ℕ → Fin d → ℝ} {t ub : ℕ → ℝ} {zBest : ℕ → Fin d → ℝ}
    (h : IsReverseNormCutSeq Z f Q K z t ub zBest) :
    ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ (1 + 4 * K * R / eps) ^ d ∧
      Q (z T) - t T ≤ eps ∧ ub T - (f (z T) + t T) ≤ eps ∧
      zBest T ∈ Z ∧ f (zBest T) + Q (zBest T) ≤ sInf ((fun w ↦ f w + Q w) '' Z) + eps ∧
      z T ∈ Z ∧ f (z T) + Q (z T) ≤ sInf ((fun w ↦ f w + Q w) '' Z) + eps := by
  rcases hK.eq_or_lt with rfl | hKpos
  · have hq1 : Q (z 1) - t 1 ≤ eps := by
      have h0 : z 0 ∈ Finset.image z (Finset.range 1) :=
        Finset.mem_image_of_mem z (Finset.mem_range.mpr Nat.zero_lt_one)
      have hrc : Q (z 0) - 0 * l1Norm (z 1 - z 0) ≤
          lowerApprox Q 0 (Finset.image z (Finset.range 1)) (z 1) := by
        rw [← reverseNormCut_def Q 0 (z 0) (z 1)]
        exact reverseNormCut_le_lowerApprox Q 0 h0 (z 1)
      have hlip0 : |Q (z 1) - Q (z 0)| ≤ 0 * l1Norm (z 1 - z 0) :=
        hLip (z 1) (h.mem_Z 1) (z 0) (h.mem_Z 0)
      rw [h.t_eq 1 le_rfl]
      linarith [(abs_sub_le_iff.mp hlip0).1]
    have hopt := reverseNormCut_incumbent_eps_opt h hLip le_rfl (eps := eps)
    obtain ⟨hz1, hz1_opt, hub1⟩ := hopt.2 hq1
    obtain ⟨hzb1, hzb1_opt⟩ := hopt.1 hub1
    refine ⟨1, le_rfl, ?_, hq1, hub1, hzb1, hzb1_opt, hz1, hz1_opt⟩
    simp
  · classical
    have hex : ∃ k : ℕ, 1 ≤ k ∧ Q (z k) - t k ≤ eps := by
      obtain ⟨k, hk, hq, _⟩ := reverseNormCut_pos_terminates hZc hLip heps h
      exact ⟨k, hk, hq⟩
    let T : ℕ := Nat.find hex
    have hT_spec : 1 ≤ T ∧ Q (z T) - t T ≤ eps := Nat.find_spec hex
    have hT_min : ∀ j < T, ¬ (1 ≤ j ∧ Q (z j) - t j ≤ eps) :=
      fun j hj ↦ Nat.find_min hex hj
    have hsep : ∀ i < T, ∀ j < T, i ≠ j → eps / (2 * K) < l1Norm (z i - z j) := by
      intro i hi j hj hij
      wlog hlt : i < j generalizing i j
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
        rw [l1Norm_sub_comm]
        exact this j hj i hi hij.symm hji
      by_contra hle
      push Not at hle
      have hdist : 2 * K * l1Norm (z j - z i) ≤ eps := by
        rw [l1Norm_sub_comm]
        calc 2 * K * l1Norm (z i - z j) ≤ 2 * K * (eps / (2 * K)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = eps := mul_div_cancel₀ eps (by positivity)
      have hloc := reverseNormCut_local_gap h hLip i (h.mem_Z j) hdist
      have hj1 : 1 ≤ j := by omega
      have hne_fin : (Finset.image z (Finset.range (i + 1))).Nonempty :=
        ⟨z 0, Finset.mem_image_of_mem z (Finset.mem_range.mpr (Nat.succ_pos _))⟩
      have hsub_fin : Finset.image z (Finset.range (i + 1)) ⊆
          Finset.image z (Finset.range j) :=
        Finset.image_subset_image (Finset.range_mono (by omega))
      have hmono := lowerApprox_mono_finset Q K hne_fin hsub_fin (z j)
      have hqj : Q (z j) - t j ≤ eps := by
        rw [h.t_eq j hj1]
        exact (sub_le_sub_left hmono _).trans hloc
      exact hT_min j hj ⟨hj1, hqj⟩
    have hcard := card_le_of_pairwise_l1_dist_gt hR hsub heps (by positivity : 0 < 2 * K)
      (fun i _ ↦ h.mem_Z i) hsep
    have hbound : (T : ℝ) ≤ (1 + 4 * K * R / eps) ^ d := by
      simpa [mul_assoc, show (2 : ℝ) * (2 * K) = 4 * K by ring] using hcard
    have hopt := reverseNormCut_incumbent_eps_opt h hLip hT_spec.1 (eps := eps)
    obtain ⟨hzT, hzT_opt, hubT⟩ := hopt.2 hT_spec.2
    obtain ⟨hzbT, hzbT_opt⟩ := hopt.1 hubT
    exact ⟨T, hT_spec.1, hbound, hT_spec.2, hubT, hzbT, hzbT_opt, hzT, hzT_opt⟩

end ReverseNormCutAlgorithm

/-! ### 4. Augmented Lagrangian Cuts: Weak/Strong Duality and Validity -/

/-- At `mu = 0`, membership of `(0, rho)` in `dualConstraintSet m rho` reduces to `0 ≤ rho`. -/
lemma zero_pair_mem_dualConstraintSet (m : ℕ) (rho : ℝ) :
    ((0 : Fin m → ℝ), rho) ∈ dualConstraintSet m rho ↔ 0 ≤ rho := by
  simp [mem_dualConstraintSet_iff]

namespace TwoBlockMILP
section ALCuts
open scoped Matrix
variable {m n d : ℕ} (P : TwoBlockMILP m n d)

/-- Weak duality for the augmented Lagrangian relaxation value function: for every `(mu, beta)` in
`dualConstraintSet m rho`, `P.alRelaxFun z mu beta ≤ P.penaltyValueFun rho z`. -/
theorem alRelaxFun_le_penaltyValueFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z : Fin d → ℝ) {mu : Fin m → ℝ} {beta rho : ℝ}
    (hw : (mu, beta) ∈ dualConstraintSet m rho) :
    P.alRelaxFun z mu beta ≤ P.penaltyValueFun rho z := by
  obtain ⟨x, hx, hval⟩ := P.valueFun_attained hX hXc z 0 rho
  rw [P.penaltyValueFun_apply, ← hval]
  have hle := P.alRelaxFun_le_of_mem hXc hx z mu beta
  have hdot : mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) ≤
      ‖mu‖ * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
    (le_abs_self _).trans (abs_dotProduct_le_norm_mul_l1Norm mu _)
  have hnorm_nn : 0 ≤ l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := l1Norm_nonneg _
  have hsum_le : beta + ‖mu‖ ≤ rho := (mem_dualConstraintSet_iff.mp hw).2
  have hzero : P.aRealᵀ *ᵥ (0 : Fin m → ℝ) = 0 := Matrix.mulVec_zero _
  calc P.alRelaxFun z mu beta
      ≤ P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
          beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := hle
    _ ≤ P.cReal ⬝ᵥ x + (beta + ‖mu‖) * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by linarith
    _ ≤ P.cReal ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
          gcongr
    _ = (P.cReal + P.aRealᵀ *ᵥ 0) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
          rw [hzero, add_zero]

/-- Setting `mu = 0` in `P.alRelaxFun` recovers `P.penaltyValueFun`. -/
theorem alRelaxFun_zero_eq_penaltyValueFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z : Fin d → ℝ) (rho : ℝ) : P.alRelaxFun z 0 rho = P.penaltyValueFun rho z := by
  rw [P.alRelaxFun_eq_valueFun_sub hX hXc z 0 rho, P.penaltyValueFun_apply, zero_dotProduct,
    add_zero]

/-- Strong duality for the augmented Lagrangian relaxation: for `0 ≤ rho`,
`P.penaltyValueFun rho z = sSup ((fun w ↦ P.alRelaxFun z w.1 w.2) '' dualConstraintSet m rho)`,
attained at `(0, rho) ∈ dualConstraintSet m rho`. -/
theorem penaltyValueFun_eq_sSup_alRelaxFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (z : Fin d → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    P.penaltyValueFun rho z =
      sSup ((fun w : (Fin m → ℝ) × ℝ ↦ P.alRelaxFun z w.1 w.2) '' dualConstraintSet m rho) := by
  have hmem0 : ((0 : Fin m → ℝ), rho) ∈ dualConstraintSet m rho :=
    (zero_pair_mem_dualConstraintSet m rho).mpr hrho
  have heq0 : P.alRelaxFun z 0 rho = P.penaltyValueFun rho z :=
    P.alRelaxFun_zero_eq_penaltyValueFun hX hXc z rho
  refine le_antisymm ?_ ?_
  · have hbdd : BddAbove ((fun w : (Fin m → ℝ) × ℝ ↦ P.alRelaxFun z w.1 w.2) ''
        dualConstraintSet m rho) :=
      ⟨P.penaltyValueFun rho z, fun _ ⟨w, hw, hweq⟩ ↦
        hweq ▸ P.alRelaxFun_le_penaltyValueFun hX hXc z hw⟩
    rw [← heq0]
    exact le_csSup hbdd ⟨(0, rho), hmem0, rfl⟩
  · refine csSup_le ⟨P.alRelaxFun z 0 rho, ⟨(0, rho), hmem0, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact P.alRelaxFun_le_penaltyValueFun hX hXc z hw

/-- Validity of the augmented Lagrangian cut with respect to `P.alRelaxFun` for `0 ≤ beta`. -/
theorem alCut_le_alRelaxFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (zBar z : Fin d → ℝ) (mu : Fin m → ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    P.alCut zBar mu beta z ≤ P.alRelaxFun z mu beta := by
  obtain ⟨x, hx, hval⟩ := P.alRelaxFun_attained hX hXc z mu beta
  rw [P.alCut_def, ← hval]
  have hle := P.alRelaxFun_le_of_mem hXc hx zBar mu beta
  have hsplit : P.aReal *ᵥ x + P.bReal *ᵥ z =
      (P.aReal *ᵥ x + P.bReal *ᵥ zBar) + P.bReal *ᵥ (z - zBar) := by
    rw [Matrix.mulVec_sub]; abel
  have htri : l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ zBar) - l1Norm (P.bReal *ᵥ (z - zBar)) ≤
      l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
    have hadd : (P.aReal *ᵥ x + P.bReal *ᵥ zBar) =
        (P.aReal *ᵥ x + P.bReal *ᵥ z) + (-(P.bReal *ᵥ (z - zBar))) := by
      rw [hsplit]; abel
    have h1 := l1Norm_add_le (P.aReal *ᵥ x + P.bReal *ᵥ z) (-(P.bReal *ᵥ (z - zBar)))
    rw [← hadd, l1Norm_neg] at h1
    linarith
  have hmul : beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ zBar) -
      beta * l1Norm (P.bReal *ᵥ (z - zBar)) ≤ beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left htri hbeta
  have hdot : mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) =
      mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ zBar) + mu ⬝ᵥ (P.bReal *ᵥ (z - zBar)) := by
    rw [hsplit, dotProduct_add]
  linarith

/-- Validity of the augmented Lagrangian cut with respect to `P.penaltyValueFun` for any
`(mu, beta) ∈ dualConstraintSet m rho`. -/
theorem alCut_le_penaltyValueFun (hX : P.X.Nonempty) (hXc : IsCompact P.X)
    (zBar z : Fin d → ℝ) {mu : Fin m → ℝ} {beta rho : ℝ}
    (hw : (mu, beta) ∈ dualConstraintSet m rho) :
    P.alCut zBar mu beta z ≤ P.penaltyValueFun rho z :=
  (P.alCut_le_alRelaxFun hX hXc zBar z mu (mem_dualConstraintSet_iff.mp hw).1).trans
    (P.alRelaxFun_le_penaltyValueFun hX hXc z hw)

/-- At its anchor point `zBar`, `P.alCut zBar mu beta zBar` equals `P.alRelaxFun zBar mu beta`. -/
@[simp, grind =] lemma alCut_self (zBar : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) :
    P.alCut zBar mu beta zBar = P.alRelaxFun zBar mu beta := by
  simp [alCut_def]

/-- Tightness characterization of an augmented Lagrangian cut at its anchor point `zBar`. -/
theorem alCut_tight_iff (zBar : Fin d → ℝ) (mu : Fin m → ℝ) (beta rho : ℝ) :
    P.alCut zBar mu beta zBar = P.penaltyValueFun rho zBar ↔
      P.alRelaxFun zBar mu beta = P.penaltyValueFun rho zBar := by
  rw [P.alCut_self]

end ALCuts
end TwoBlockMILP
end Papers.arxiv_2102_11980
